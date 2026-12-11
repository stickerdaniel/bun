use super::{Left, Seat, lanes_for, may_free, reserved};

const GB: usize = 1_000_000_000;

#[test]
fn admits_lanes() {
    // 64 GB, of which 4 for the other VMs: 5 lanes of 12 GB fit.
    assert_eq!(lanes_for(64 * GB, 4 * GB, 12 * GB, 546, 8), 5);
    assert_eq!(lanes_for(64 * GB, 4 * GB, 12 * GB, 546, 4), 4);
    // One for 16 files at most.
    assert_eq!(lanes_for(64 * GB, 0, 12 * GB, 17, 8), 2);
    assert_eq!(lanes_for(64 * GB, 0, 12 * GB, 16, 8), 1);
    // Not even one fits: the first VM lints them all the same.
    assert_eq!(lanes_for(8 * GB, 4 * GB, 12 * GB, 546, 8), 1);
    // No typed files: only the first VM.
    assert_eq!(lanes_for(64 * GB, 0, 12 * GB, 0, 8), 1);
}

fn seats(lanes: &[bool]) -> Vec<Seat> {
    let seat = |&is_lane: &bool| Seat {
        is_lane,
        ..Seat::default()
    };
    lanes.iter().map(seat).collect()
}

/// Typed files are left, heavy ones aren't.
const TYPED: Left = Left {
    has_heavy: false,
    is_done_with_heavy: true,
    is_done_with_typed: false,
};

#[test]
fn frees_a_lane_but_never_the_first() {
    let all = seats(&[true, true, true]);
    let free = |at, too_much| may_free(all.iter().copied(), Some(TYPED), at, too_much);
    assert!(free(1, true));
    assert!(free(2, true));
    assert!(!free(0, true));
    assert!(!free(1, false));
}

#[test]
fn keeps_the_first_and_one_more() {
    let all = seats(&[true, true]);
    assert!(!may_free(all.iter().copied(), Some(TYPED), 1, true));
}

#[test]
fn frees_one_at_a_time() {
    let mut all = seats(&[true, true, true, true]);
    all[3].is_freed = true;
    assert!(!may_free(all.iter().copied(), Some(TYPED), 1, true));
    all[3].is_gone = true;
    assert!(may_free(all.iter().copied(), Some(TYPED), 1, true));
}

#[test]
fn counts_the_first_once_when_it_is_heavy_and_a_lane() {
    let all = seats(&[true, true, false]);
    let left = |has_heavy, is_done_with_typed| {
        Some(Left {
            has_heavy,
            is_done_with_heavy: !has_heavy,
            is_done_with_typed,
        })
    };
    assert_eq!(reserved(all.iter().copied(), left(true, false)), 2);
    assert_eq!(reserved(all.iter().copied(), left(true, true)), 1);
    assert_eq!(reserved(all.iter().copied(), left(false, true)), 0);
    assert_eq!(reserved(all.iter().copied(), None), 0);
}

#[test]
fn without_typed_files_keeps_the_first_while_it_has_heavy_files() {
    let left = |has_heavy| {
        Some(Left {
            has_heavy,
            is_done_with_heavy: true,
            is_done_with_typed: true,
        })
    };
    let three = seats(&[true, false, false]);
    assert!(may_free(three.iter().copied(), left(true), 1, true));
    let two = seats(&[true, false]);
    assert!(!may_free(two.iter().copied(), left(true), 1, true));
    assert!(may_free(two.iter().copied(), left(false), 1, true));
}
