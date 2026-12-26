//! Find sharp witnesses for the four-residue certificate at small primes.
//! A minimal non-fitting signed set can be scaled to contain 1.  A mask
//! indexes all signed unit coefficients modulo p², including those that
//! need not fit 1, so testing deletion of the anchor is exact.
fn main() {
    for p in [3usize, 5, 7, 11, 13] {
        let n = p * p;
        let units: Vec<_> = (1..=n / 2).filter(|u| u % p != 0).collect();
        assert!(units.len() < 128);
        let masks: Vec<u128> = units
            .iter()
            .map(|&u| {
                units.iter().enumerate().fold(0u128, |mask, (j, &a)| {
                    let y = u * a % n;
                    mask | (((y.min(n - y) < p) as u128) << j)
                })
            })
            .collect();
        let mut count = [0; 5];
        let mut first = [const { None }; 5];
        let mut test = |idx: &[usize]| {
            let all = idx.iter().fold(u128::MAX, |acc, &i| acc & masks[i]);
            if all != 0 {
                return;
            }
            let mut witnesses = Vec::new();
            for &i in idx {
                let fit = idx
                    .iter()
                    .filter(|&&j| i != j)
                    .fold(u128::MAX, |acc, &j| acc & masks[j]);
                if fit == 0 {
                    return;
                }
                witnesses.push(units[fit.trailing_zeros() as usize]);
            }
            let k = idx.len();
            count[k] += 1;
            first[k].get_or_insert_with(|| {
                (idx.iter().map(|&i| units[i]).collect::<Vec<_>>(), witnesses)
            });
        };
        for i in 1..units.len() {
            test(&[0, i]);
            for j in i + 1..units.len() {
                test(&[0, i, j]);
                for k in j + 1..units.len() {
                    test(&[0, i, j, k]);
                }
            }
        }
        println!("p={p} minimal signed sets containing 1 by cardinality 2,3,4: {:?}; first (set, deletion coefficients) {:?}", &count[2..], &first[2..]);
    }
}
