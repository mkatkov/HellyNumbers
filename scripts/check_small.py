"""Compare the small-radius formula with direct enumeration of modular fits."""

from collections import Counter
from math import gcd, isqrt
import unittest


def eligible_primes(n):
    p = 2
    while True:
        if n % p and all(p % t for t in range(2, isqrt(p) + 1)):
            yield p
        p += 1


def predict(n, h, q):
    """Assume h is below the second eligible prime and n > h² + (h-1)²."""
    if h < q:
        return 0 if all(gcd(a, n) > 1 for a in range(2, n - 1)) else 2
    d = 0
    while q ** (d + 1) <= h:
        d += 1
    r, power = 1, q % n
    while power not in (1, n - 1):
        r += 1
        power = power * q % n
    if r <= 2 * d:
        raise ValueError(f"Unexpected order for n={n}, h={h}, q={q}")
    return 3 if r <= 3 * d else 2


def enumerate_helly(n, h):
    """Anchor one unit at 1 by scaling. Sign duplicates cannot be critical."""
    units = [i for i in range(1, n // 2 + 1) if gcd(i, n) == 1]
    masks = []
    for u in units:
        row = 0
        for i, a in enumerate(units):
            residue = u * a % n
            if min(residue, n - residue) <= h:
                row |= 1 << i
        masks.append(row)

    # A failed proper prefix rules out minimality. No size cutoff is used.
    def extend(start, common, deletions):
        best = 0
        for i in range(start, len(masks)):
            row = masks[i]
            full = common & row
            if full:
                drops = [mask & row for mask in deletions] + [common]
                best = max(best, extend(i + 1, full, drops))
            elif all(mask & row for mask in deletions):
                # Removing the new index restores the fitting prefix.
                best = max(best, len(deletions) + 1)
        return best

    return extend(1, masks[0], [(1 << len(units)) - 1])


class SmallRadius(unittest.TestCase):
    def test_small_moduli(self):
        counts = Counter()
        for n in range(2, 251):
            primes = eligible_primes(n)
            q, second = next(primes), next(primes)
            for h in range(1, second):
                if n <= h * h + (h - 1) ** 2:
                    break
                with self.subTest(n=n, h=h):
                    expected = predict(n, h, q)
                    self.assertEqual(enumerate_helly(n, h), expected)
                    counts[expected] += 1
        self.assertEqual(counts, {0: 5, 2: 916, 3: 14})

    def test_order_branches(self):
        # At h = 4 the orders at 63 and 33 are respectively 3d and 3d - 1.
        for n, h, value in [(2, 1, 0), (5, 1, 2), (7, 2, 3), (63, 4, 3),
                            (33, 4, 3), (11, 2, 2), (315, 8, 2)]:
            with self.subTest(n=n, h=h):
                q = next(eligible_primes(n))
                self.assertEqual(predict(n, h, q), value)
                self.assertEqual(enumerate_helly(n, h), value)


if __name__ == "__main__":
    unittest.main()
