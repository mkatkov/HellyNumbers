import HellyNumbers.Primorial

/-! # A primorial bound for the cubic classification range

The primorial grows by at least three at every step after the first prime.
For indices at least three the ratio of successive cubes is at most 64/27.
-/

namespace HellyNumbers

theorem cube_product {j : ℕ} (many : 3 ≤ j) : j ^ 3 ≤ 16 * firstProduct (j - 2) := by
  induction j, many using Nat.le_induction with
  | base => norm_num [firstProduct, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two]
  | succ j many ih =>
    have prime : 3 ≤ Nat.nth Nat.Prime (j - 2) := by
      rw [← Nat.nth_prime_one_eq_three, Nat.nth_le_nth Nat.infinite_setOf_prime]
      omega
    have step : (j + 1) ^ 3 ≤ j ^ 3 * 3 := by
      have ratio := Nat.pow_le_pow_left (show 3 * (j + 1) ≤ 4 * j by omega) 3
      linarith [Nat.zero_le (j ^ 3)]
    rw [show j + 1 - 2 = j - 2 + 1 by omega, firstProduct, Finset.prod_range_succ, ← mul_assoc]
    exact step.trans (Nat.mul_le_mul ih prime)

end HellyNumbers
