use helly_examples::{gcd, Instance};
use std::collections::BTreeSet;

#[test]
fn graph_classes_and_stabilizers() {
    let shapes = ["empty", "adjacent", "matching", "paw", "cycle", "complete"];
    for (p, anchored, expected) in [
        (7, 0, [0; 6]),
        (11, 12, [0, 2, 0, 0, 1, 0]),
        (13, 6, [0, 0, 1, 0, 1, 0]),
        (17, 41, [2, 6, 1, 0, 2, 1]),
        (19, 52, [3, 0, 0, 4, 6, 0]),
        (23, 104, [10, 8, 1, 3, 4, 0]),
        (29, 372, [20, 35, 5, 6, 27, 1]),
        (31, 388, [20, 30, 1, 1, 45, 0]),
    ] {
        let x = Instance::new(p * p, p - 1);
        let mut counts = [0; 6];
        let mut total = 0;
        for (u, stab) in x.fours() {
            let a = x.verify(&u).unwrap();
            let (_, name) = x.graph(&u, &a);
            counts[shapes.iter().position(|&s| s == name).unwrap()] += 1;
            total += 4 / stab;
        }
        assert_eq!(counts, expected, "p={p}");
        assert_eq!(total, anchored, "p={p}");
    }
}

#[test]
fn full_subset_crosscheck() {
    // Do not assume either anchoring or private-witness pruning.
    for n in 3..=25 {
        for h in 1..=n / 2 {
            let x = Instance::new(n, h);
            let units: Vec<_> = (1..=n / 2).filter(|&i| gcd(n, i) == 1).collect();
            let mut all = BTreeSet::new();
            for subset in 1..1usize << units.len() {
                let row: Vec<_> = units
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &u)| (subset >> i & 1 == 1).then_some(u))
                    .collect();
                if x.verify(&row).is_some() {
                    all.insert(x.orbit(&row).0);
                }
            }
            let mut found = BTreeSet::new();
            x.search(usize::MAX, |u| {
                assert!(x.verify(u).is_some());
                found.insert(x.orbit(u).0);
            });
            assert_eq!(all, found, "n={n}, h={h}");
        }
    }
}

#[test]
fn nonmonotone_boundary_at_fifteen() {
    for n in 31..=225 {
        if gcd(n, 30030) != 1 {
            continue;
        }
        let x = Instance::new(n, 15);
        let mut best = 0;
        x.search(usize::MAX, |u| best = best.max(u.len()));
        let expected = match n {
            31 => 0,
            37 => 10,
            41 | 43 | 47 => 8,
            53 | 59 => 6,
            61..=101 | 107 | 109 | 127 => 5,
            _ => 4,
        };
        assert_eq!(best, expected, "n={n}");
        assert_eq!(x.verify(&[30, 15, 10, 6]).is_some(), n >= 73);
    }
    assert!(Instance::new(127, 15).verify(&[1, 2, 19, 38, 40]).is_some());
}

#[test]
fn threshold_examples_between_prime_gaps() {
    // Eligible primes 2,3,5,q. Check each proposed representative directly.
    // The orbit check compares all units, independent of the classification.
    for (n, q, count) in [(11027, 7, 6), (7_i64.pow(6), 11, 10)] {
        let h = 15 * q;
        assert!(h * h < n);
        let x = Instance::new(n, h);
        let mut reps = BTreeSet::new();
        for t in 1..=2 {
            for v in 1..=q / 2 {
                let row = [2 * h, h, 10 * q, 6 * q * t, 30 * v];
                assert!(x.verify(&row).is_some());
                assert!(reps.insert(x.orbit(&row).0));
            }
        }
        assert_eq!(reps.len(), count);
    }
}

#[test]
fn two_powers_of_the_first_eligible_prime() {
    // N excludes 3, so both 2 and 4 lie strictly below the next prime 5.
    let x = Instance::new(3_i64.pow(11), 385);
    let mut reps = BTreeSet::new();
    for (r, count) in [(2, 16), (4, 2)] {
        let before = reps.len();
        for a in 1..=5 / r {
            for b in 1..=7 / r {
                for c in 1..=11 / r {
                    if (a * b * c) % 3 == 0 {
                        continue;
                    }
                    let row = [385 * r, 385, 77 * r * a, 55 * r * b, 35 * r * c];
                    assert!(x.verify(&row).is_some());
                    assert!(reps.insert(x.orbit(&row).0));
                }
            }
        }
        assert_eq!(reps.len() - before, count);
    }
}
