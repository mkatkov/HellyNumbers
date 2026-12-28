"""Check transcription against compiled Lean statements and the Rust oracle."""
from collections import Counter
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]
SEARCH = ROOT / "HellyNumbers/Search"
ORACLE = (ROOT / "experiments/results/oracle.txt").read_text()
PAPER = (ROOT / "latex/main.tex").read_text()


class Tables(unittest.TestCase):
    def test_census(self):
        names = "empty adjacent matching paw cycle complete".split()
        table = PAPER.split(r"\cmidrule(lr){4-7}")[1].split(r"\bottomrule")[0]
        rows = [list(map(int, re.findall(r"\d+", line)))
                for line in table.splitlines() if line.lstrip()[:1].isdigit()]
        self.assertEqual([r[0] for r in rows], [7, 11, 13, 17, 19, 23, 29, 31])
        for p, *printed in rows:
            lean = (SEARCH / f"Census{p}.lean").read_text()
            values = re.search(rf"census {p} = \[([\d, ]+)\]", lean)[1]
            anchored, total, *bins = map(int, values.split(","))
            records = re.findall(rf"^p={p} (\w+) stab=(\d+)", ORACLE, re.M)
            counts = Counter(name for name, _ in records)
            self.assertEqual(bins, [counts[name] for name in names], p)
            self.assertEqual(total, len(records), p)
            self.assertEqual(total, sum(bins), p)
            self.assertEqual(anchored, sum(4 // int(s) for _, s in records), p)
            e, a, m, t, c, k = bins
            self.assertEqual(printed, [anchored, total, e, a+m, t+c, k], p)

    def test_examples(self):
        lean = (SEARCH / "Graphs.lean").read_text()
        cases = re.findall(r"^    example29 ([\d ]+) = true", lean, re.M)
        # Numeric order of the six outcomes of Search.shape.
        labels = ["Empty", "Two adjacent edges", "Matching",
                  "Triangle with pendant edge", "Four-cycle", "Complete"]
        rows = re.findall(r"^([^&\n]+) & \$\(1, ([\d, ]+)\)\$ & \$\(([\d, ]+)\)\$",
                          PAPER, re.M)
        self.assertCountEqual([name for name, _, _ in rows], labels)
        self.assertCountEqual([list(map(int, case.split())) for case in cases],
                              [list(map(int, (u + "," + a).split(","))) + [labels.index(name)]
                               for name, u, a in rows])

    def test_radius(self):
        cases = re.findall(r"^N=(\d+) h=15 H=(\d+)", ORACLE, re.M)
        self.assertEqual(len(cases), 38)
        bounds = [pair for path in SEARCH.glob("Batch*.lean")
                  for pair in re.findall(r"upper (\d+) 15 (\d+) = true", path.read_text())]
        self.assertCountEqual(bounds, cases)
        exact = re.findall(r"HellyNumber (\d+) 15 (\d+)", (SEARCH / "Fifteen.lean").read_text())
        self.assertCountEqual(exact + [("31", "0")], cases)

        # Parse every branch, including the exceptional set and the fallback.
        tex = "".join(PAPER.split())
        formula = re.search(r"H\(N,15\)=\\begin\{cases\}(.*?)\\end\{cases\}", tex)
        self.assertIsNotNone(formula)
        rows = formula[1].split(r"\\")
        fallback, condition = rows.pop().split("&")
        self.assertEqual(condition, r"\text{otherwise}.")
        values = {}
        for row in rows:
            value, condition = row.rstrip(",").split("&")
            for clause in condition.split(r"\text{or}"):
                single = re.fullmatch(r"N=(\d+)", clause)
                interval = re.fullmatch(r"(\d+)\\leN\\le(\d+)", clause)
                exceptions = re.fullmatch(r"N\\in\\\{([\d,]+)\\\}", clause)
                if single:
                    moduli = [int(single[1])]
                elif interval:
                    lo, hi = map(int, interval.groups())
                    self.assertLessEqual(lo, hi)
                    moduli = range(lo, hi + 1)
                elif exceptions:
                    moduli = map(int, exceptions[1].split(","))
                else:
                    self.fail(f"Unknown radius-15 condition {clause}")
                for n in moduli:
                    self.assertTrue(30 < n <= 225, clause)
                    self.assertNotIn(n, values, f"Overlapping conditions at {n}")
                    values[n] = value
        for n, h in cases:
            self.assertEqual(values.get(int(n), fallback), h, f"Printed value at N={n}")


if __name__ == "__main__":
    unittest.main()
