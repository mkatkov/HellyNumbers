import HellyNumbers.Formula

/-! # The unsigned interval below the second eligible prime

Every prime factor of a short positive unit is eligible. Thus below
the second eligible prime only powers of the first can occur.
-/

namespace HellyNumbers
open Finset

variable {N h u : ℕ}

/-- The first eligible prime is a lower bound for all prime factors of a unit. -/
private theorem first_le_factor (one : 1 < N) (cop : u.Coprime N) {q : ℕ}
    (prime : Nat.Prime q) (dv : q ∣ u) : Nat.nth (eligible N) 0 ≤ q := by
  classical
  have e : eligible N q := ⟨prime, cop.of_dvd_left dv⟩
  rw [← Nat.nth_count e]
  exact Nat.nth_monotone (infinite_eligible one) (Nat.zero_le _)

/-- Below the first eligible prime the only positive short unit is one. -/
theorem below_first_eq_one (one : 1 < N) (first : h < Nat.nth (eligible N) 0)
    (pos : 0 < u) (le : u ≤ h) (cop : u.Coprime N) : u = 1 := by
  by_contra ne
  have dv := Nat.minFac_dvd u
  exact first.not_ge ((first_le_factor one cop (Nat.minFac_prime ne) dv).trans
    ((Nat.le_of_dvd pos dv).trans le))

/-- A positive short unit has no possible prime factor other than the first. -/
theorem single_prime_powers (one : 1 < N) (second : h < cost N 2)
    (pos : 0 < u) (le : u ≤ h) (cop : u.Coprime N) :
    ∃ n : ℕ, u = (Nat.nth (eligible N) 0) ^ n := by
  unfold cost at second
  rw [show (range 2).erase 0 = {1} by decide, prod_singleton] at second
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' ?_⟩
  intro q prime dv
  have e : eligible N q := ⟨prime, cop.of_dvd_left dv⟩
  have lt := (Nat.le_of_dvd pos dv).trans_lt (le.trans_lt second)
  exact le_antisymm (Nat.le_nth_of_lt_nth_succ lt e) (first_le_factor one cop prime dv)

/-- Exact unsigned interval as a consecutive block of powers. -/
theorem single_prime_iff (one : 1 < N) (hp : 0 < h) (second : h < cost N 2) :
    0 < u ∧ u ≤ h ∧ u.Coprime N ↔
      ∃ n ≤ Nat.log (Nat.nth (eligible N) 0) h, u = (Nat.nth (eligible N) 0) ^ n := by
  have e := Nat.nth_mem_of_infinite (infinite_eligible one) 0
  constructor
  · rintro ⟨pos, le, cop⟩
    obtain ⟨n,rfl⟩ := single_prime_powers one second pos le cop
    exact ⟨n, Nat.le_log_of_pow_le e.1.one_lt le, rfl⟩
  rintro ⟨n,bound,rfl⟩
  exact ⟨Nat.pow_pos e.1.pos,Nat.pow_le_of_le_log hp.ne' bound,e.2.pow_left n⟩

/-- A positive power up to twice the exponent radius cannot return to either sign of one. -/
theorem short_pow_ne {q d N h n : ℕ} (q2 : 2 ≤ q) (small : q ^ d ≤ h)
    (big : h ^ 2 + 1 < N) (pos : 0 < n) (bound : n ≤ 2 * d) :
    (q : ZMod N) ^ n ≠ 1 ∧ (q : ZMod N) ^ n ≠ -1 := by
  have up : q ^ n ≤ h ^ 2 := by
    apply le_trans (Nat.pow_le_pow_right (by omega : 0 < q) bound)
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left small 2
  have lo : 1 < q ^ n := Nat.one_lt_pow pos.ne' q2
  rw [← Nat.cast_pow]
  constructor
  · intro eq
    have dv : N ∣ q ^ n - 1 := (ZMod.natCast_eq_zero_iff ..).mp (by
      rw [Nat.cast_sub (by omega), Nat.cast_one, eq, sub_self])
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv
  intro eq
  have dv : N ∣ q ^ n + 1 := (ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_add, Nat.cast_one, eq, neg_add_cancel])
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv

end HellyNumbers
