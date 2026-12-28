//! Independent exhaustive checks for small moduli. All products use i64.
use std::collections::{BTreeMap, BTreeSet};
pub fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
pub fn signed(a: i64, n: i64) -> i64 {
    (a + n / 2).rem_euclid(n) - n / 2
}

pub struct Instance {
    pub n: i64,
    pub h: i64,
    units: Vec<i64>,
}
impl Instance {
    pub fn new(n: i64, h: i64) -> Self {
        assert!(n > 1 && n <= i32::MAX as i64 && h > 0);
        Self {
            n,
            h,
            units: (1..=n / 2).filter(|&u| gcd(u, n) == 1).collect(),
        }
    }

    /// Direct check with no prefix pruning. Returns one witness per deletion.
    pub fn verify(&self, u: &[i64]) -> Option<Vec<i64>> {
        assert!(u
            .iter()
            .all(|&x| x > 0 && x < self.n && gcd(x, self.n) == 1));
        let mut witnesses = vec![0; u.len()];
        for &a in &self.units {
            let mut misses = u
                .iter()
                .enumerate()
                .filter(|&(_, &x)| signed(a * x, self.n).abs() > self.h);
            let (i, _) = misses.next()?;
            if misses.next().is_none() {
                witnesses[i] = a;
            }
        }
        witnesses.iter().all(|&a| a > 0).then_some(witnesses)
    }

    /// Enumerate every anchored obstruction of size at most limit. For each
    /// multiplier retain the unique missed index, or None for a full fit.
    /// A multiplier with two misses can never become a deletion witness.
    pub fn search(&self, limit: usize, mut visit: impl FnMut(&[i64])) {
        let rows: Vec<_> = self.units.iter().map(|&a| (a, None)).collect();
        self.extend(&mut vec![], 0, &rows, limit, &mut visit);
    }
    fn extend(
        &self,
        u: &mut Vec<i64>,
        start: usize,
        rows: &[(i64, Option<usize>)],
        limit: usize,
        visit: &mut impl FnMut(&[i64]),
    ) {
        if u.len() >= limit {
            return;
        }
        let end = if u.is_empty() { 1 } else { self.units.len() };
        let mut next = Vec::with_capacity(rows.len());
        let mut private = vec![false; u.len() + 1];
        for k in start..end {
            let x = self.units[k];
            next.clear();
            private.fill(false);
            let mut fits = false;
            for &(a, miss) in rows {
                let m = if signed(a * x, self.n).abs() <= self.h {
                    miss
                } else if miss.is_none() {
                    Some(u.len())
                } else {
                    continue;
                };
                if let Some(i) = m {
                    private[i] = true;
                } else {
                    fits = true;
                }
                next.push((a, m));
            }
            // A private witness for a final index remains private in every
            // prefix containing it. Stop at the first infeasible prefix.
            if private.contains(&false) {
                continue;
            }
            u.push(x);
            if !fits {
                visit(u);
            } else {
                self.extend(u, k + 1, &next, limit, visit);
            }
            u.pop();
        }
    }

    /// Enumerate the entire scaling group modulo sign, including stabilizers.
    pub fn orbit(&self, u: &[i64]) -> (Vec<i64>, usize) {
        let mut forms = BTreeSet::new();
        for &a in &self.units {
            let mut row: Vec<_> = u.iter().map(|&x| signed(a * x, self.n).abs()).collect();
            row.sort_unstable();
            forms.insert(row);
        }
        let stab = self.units.len() / forms.len();
        assert_eq!(stab * forms.len(), self.units.len());
        (forms.pop_first().unwrap(), stab)
    }
    pub fn graph(&self, u: &[i64], a: &[i64]) -> ([i64; 6], String) {
        assert_eq!(u.len(), 4);
        let mut d = [0; 6];
        let mut deg = [0; 4];
        let mut r = 0;
        for i in 0..4 {
            for j in i + 1..4 {
                let other: Vec<_> = (0..4).filter(|&k| k != i && k != j).collect();
                let (x, y) = (other[0], other[1]);
                let z = |p: usize, q: usize| signed(a[p] * u[q], self.n);
                d[r] = z(i, x) * z(j, y) - z(i, y) * z(j, x);
                assert!(d[r] == 0 || d[r].abs() == self.n);
                if d[r] != 0 {
                    deg[i] += 1;
                    deg[j] += 1;
                }
                r += 1;
            }
        }
        deg.sort_unstable();
        // On four vertices with an even edge count these sequences
        // distinguish all graph isomorphism classes.
        let name = match deg {
            [0, 0, 0, 0] => "empty",
            [0, 1, 1, 2] => "adjacent",
            [1, 1, 1, 1] => "matching",
            [1, 2, 2, 3] => "paw",
            [2, 2, 2, 2] => "cycle",
            [3, 3, 3, 3] => "complete",
            _ => panic!("parity violation"),
        };
        (d, name.to_string())
    }
    pub fn fours(&self) -> BTreeMap<Vec<i64>, usize> {
        assert!(self.n > self.h * self.h);
        let mut counts = BTreeMap::new();
        self.search(4, |u| {
            if u.len() == 4 {
                let a = self.verify(u).unwrap();
                let (rep, stab) = self.orbit(u);
                let b = self.verify(&rep).unwrap();
                assert_eq!(self.graph(u, &a).1, self.graph(&rep, &b).1);
                let c = counts.entry(rep).or_insert((0, stab));
                c.0 += 1;
            }
        });
        counts
            .into_iter()
            .map(|(u, (anchors, stab))| {
                assert_eq!(anchors * stab, 4);
                (u, stab)
            })
            .collect()
    }
}
