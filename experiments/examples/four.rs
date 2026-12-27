//! Test the exceptional two-coordinate overlaps in minimal four-element
//! families. Distinguish compatible deletion fits (one primitive vector)
//! from pairs of fits with determinant ±N. Count families of signed unit
//! classes modulo simultaneous scaling.
use std::collections::BTreeMap;

fn signed(x: i64, n: i64) -> i64 {
    let r = x.rem_euclid(n);
    if r <= n / 2 {
        r
    } else {
        r - n
    }
}

type Quad = [i64; 4];
fn normal_forms(u: Quad, n: i64) -> Vec<Quad> {
    let mut forms = Vec::new();
    for v in u {
        let inv = (1..n).find(|a| a * v % n == 1).unwrap();
        let mut rep = u.map(|x| signed(inv * x, n).abs());
        rep.sort_unstable();
        forms.push(rep);
    }
    forms.sort_unstable();
    forms.dedup();
    forms
}

fn run(p: i64) {
    let n = p * p;
    let units: Vec<_> = (1..=n / 2).filter(|a| a % p != 0).collect();
    // Every triple containing 1 can be represented with 0 < a < p.
    let masks: Vec<_> = units
        .iter()
        .map(|u| {
            (1..p)
                .filter(|a| signed(a * u, n).abs() < p)
                .fold(0_u64, |m, a| m | (1u64 << a))
        })
        .collect();
    let mut orbits = BTreeMap::new();
    let mut anchored = 0;
    for i in 1..units.len() {
        for j in i + 1..units.len() {
            let ij = masks[i] & masks[j];
            if ij == 0 {
                continue;
            }
            for k in j + 1..units.len() {
                if ij & masks[k] != 0 {
                    continue;
                }
                let ik = masks[i] & masks[k];
                let jk = masks[j] & masks[k];
                if ik == 0 || jk == 0 {
                    continue;
                }
                let u = [1, units[i], units[j], units[k]];
                let Some(&a) = units
                    .iter()
                    .find(|&&a| u[1..].iter().all(|&x| signed(a * x, n).abs() < p))
                else {
                    continue;
                };
                anchored += 1;
                let multipliers = [
                    a,
                    jk.trailing_zeros() as i64,
                    ik.trailing_zeros() as i64,
                    ij.trailing_zeros() as i64,
                ];
                let z = multipliers.map(|b| u.map(|v| signed(b * v, n)));
                let mut wraps = 0;
                for s in 0..4 {
                    for t in s + 1..4 {
                        let mut overlap = (0..4).filter(|&l| l != s && l != t);
                        let x = overlap.next().unwrap();
                        let y = overlap.next().unwrap();
                        let det = z[s][x] * z[t][y] - z[s][y] * z[t][x];
                        assert!(det == 0 || det.abs() == n);
                        wraps += usize::from(det != 0);
                    }
                }
                let forms = normal_forms(u, n);
                let value = (wraps, forms.len());
                assert_eq!(*orbits.entry(forms[0]).or_insert(value), value);
            }
        }
    }
    assert_eq!(anchored, orbits.values().map(|v| v.1).sum::<usize>());
    let mut hist = [0usize; 7];
    for (w, _) in orbits.values() {
        hist[*w] += 1;
    }
    println!(
        "p={p} anchored={anchored} orbits={} by number of nonzero determinants={hist:?}",
        orbits.len()
    );
    for (&u, &(w, _)) in &orbits {
        if w != 0 && p >= 17 {
            println!("  first inconsistent orbit {u:?}, nonzero={w}");
            break;
        }
    }
}

fn main() {
    for p in [7, 11, 13, 17, 19, 23, 29, 31] {
        run(p);
    }
}
