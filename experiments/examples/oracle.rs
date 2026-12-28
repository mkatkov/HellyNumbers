use helly_examples::{gcd, Instance};
use std::collections::BTreeMap;
fn main() {
    for p in [7, 11, 13, 17, 19, 23, 29, 31] {
        let x = Instance::new(p * p, p - 1);
        let mut graphs = BTreeMap::new();
        for (u, stab) in x.fours() {
            let a = x.verify(&u).unwrap();
            let (d, name) = x.graph(&u, &a);
            *graphs.entry(name.clone()).or_insert(0) += 1;
            println!("p={p} {name} stab={stab} U={u:?} a={a:?} det={d:?}");
        }
        eprintln!("p={p} {graphs:?}");
    }
    // All h=15 admissible moduli between 2h and h².
    for n in 31..=225 {
        if gcd(n, 30030) != 1 {
            continue;
        }
        let x = Instance::new(n, 15);
        let mut best = vec![];
        x.search(usize::MAX, |u| {
            if u.len() > best.len() {
                best = u.to_vec()
            }
        });
        let a = if best.is_empty() {
            vec![]
        } else {
            x.verify(&best).unwrap()
        };
        let sharp = x.verify(&[30, 15, 10, 6]).is_some();
        println!(
            "N={n} h=15 H={} construction={sharp} U={best:?} a={a:?}",
            best.len()
        );
    }
}
