import Mathlib.Data.Nat.Prime.Defs

/-! # Executable upper bound for normalized minimal obstructions -/

namespace HellyNumbers.Search

def bits (f : ℕ → Bool) : ℕ → ℕ
 | 0 => 0
 | n + 1 => (bits f n) ||| (if f n then 2^n else 0)
def row (N h u : ℕ) := bits (fun a => decide (a.Coprime N ∧ min (a*u%N) (N-a*u%N) ≤ h)) N

/-- The active prefix includes an outlier. The full mask contains the
multipliers fitting that prefix. Each entry of xs allows one selected
short coordinate to be dropped. n counts selected short coordinates.
Try including k+1 only if every selected coordinate remains necessary. -/
def check (N h m : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
| 0, _, _, _ => true
| k+1, full, xs, n =>
  if n+k+1 < m then true else
  let v := row N h (k+1)
  let f := full &&& v
  let ys := xs.map (· &&& v)
  (if f == full || ys.any (· == f) then true else
   if f == 0 then decide (n+1 < m) else check N h m k f (full::ys) (n+1)) &&
    check N h m k full xs n

/-- After scaling by a deletion witness, there is only one coordinate
outside the signed interval. Enumerate its unsigned representatives. -/
def upper (N h m : ℕ) : Bool :=
  (List.range (N/2+1)).all fun u => decide (u ≤ h) || check N h m h (row N h u) [] 0

end HellyNumbers.Search
