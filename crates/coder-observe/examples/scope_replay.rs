//! Observe the two synthetic histories through the viewer's replay API.

// Rust guideline compliant 2026-08-12

use coder_observe::{Phase, Replay};

fn digits(ids: impl Iterator<Item = u32>) -> u64 {
    ids.fold(0, |n, id| n * 10 + u64::from(id))
}

fn main() {
    let mut rows = Vec::new();
    for failed in [false, true] {
        let bytes = serde_json::to_vec(&Replay::demo(failed)).unwrap();
        let replay = Replay::decode(&bytes).unwrap();
        for time in [0, 400, 1300, 2100, 2500, 3600, 4200] {
            let visible = || replay.visible(time);
            let analysts = || visible().filter(|v| v.site == "Brief.analyze");
            let mut done: Vec<_> = analysts()
                .filter(|v| v.at(time) == Phase::Returned)
                .collect();
            done.sort_by_key(|v| v.end);
            let join = visible()
                .filter(|v| v.site == "Brief.join")
                .flat_map(|v| v.parents.iter().copied());
            let count = |phase| visible().filter(|v| v.at(time) == phase).count() as u64;
            rows.push([
                u64::from(failed),
                time,
                visible().count() as u64,
                analysts().count() as u64,
                digits(done.iter().map(|v| v.id)),
                digits(join),
                visible()
                    .filter(|v| v.site == "Brief.write" && v.at(time) == Phase::Returned)
                    .count() as u64,
                count(Phase::Verified),
                count(Phase::Failed),
            ]);
        }
    }
    let replay = Replay::decode(&serde_json::to_vec(&Replay::interrupted()).unwrap()).unwrap();
    for time in [800, 999, 1000, 1300, 1800] {
        let visible = || replay.visible(time);
        let count = |phase| visible().filter(|v| v.at(time) == phase).count() as u64;
        rows.push([
            2,
            time,
            visible().count() as u64,
            visible().filter(|v| v.site == "Brief.analyze").count() as u64,
            digits(visible().filter_map(|v| v.retry_of)),
            count(Phase::Denied),
            count(Phase::Waiting),
            count(Phase::Cancelled),
            count(Phase::Verified),
        ]);
    }
    println!("{}", serde_json::to_string(&rows).unwrap());
}
