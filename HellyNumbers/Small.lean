import HellyNumbers.Support

/-! # Small radii via rigidity on two common indices -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- Two distinct absolute values at most h have sum of squares at most
h² + (h − 1)², including when one value is zero. -/
private theorem pair_squares {x y : ℤ} (sx : x.natAbs ≤ h) (sy : y.natAbs ≤ h)
    (ne : |x| ≠ |y|) : x^2 + y^2 ≤ ((h^2 + (h-1)^2 : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at ne
  have b : x.natAbs ^ 2 + y.natAbs ^ 2 ≤ h^2 + (h-1)^2 := by
    rcases lt_or_gt_of_ne (show x.natAbs ≠ y.natAbs by omega) with lt|gt
    · rw [add_comm]
      exact Nat.add_le_add (Nat.pow_le_pow_left sy 2) (Nat.pow_le_pow_left (by omega) 2)
    exact Nat.add_le_add (Nat.pow_le_pow_left sx 2) (Nat.pow_le_pow_left (by omega) 2)
  rw [← sq_abs x,← sq_abs y,Int.abs_eq_natAbs,Int.abs_eq_natAbs]
  exact_mod_cast b

/-- Determinant bound for the exceptional two-coordinate overlaps. -/
theorem pair_rigid {x y : ℕ → ℤ} {V W : Finset ℕ} {i j : ℕ}
    (big : h ^ 2 + (h - 1) ^ 2 < N) (a : Represents N V x) (b : Represents N W y)
    (sx : Small h V x) (sy : Small h W y)
    (iv : i ∈ V) (iw : i ∈ W) (jv : j ∈ V) (jw : j ∈ W)
    (dx : |x i| ≠ |x j|) (dy : |y i| ≠ |y j|) :
    x i * y j = y i * x j := by
  obtain ⟨u,_,hu⟩ := a
  obtain ⟨v,_,hv⟩ := b
  have d : (N : ℤ) ∣ x i * y j - y i * x j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      hu i iv,hv j jw,hv i iw,hu j jv]
    ring
  have bx := pair_squares (sx i iv) (sx j jv) dx
  have by' := pair_squares (sy i iw) (sy j jw) dy
  have gt : ((h^2 + (h-1)^2 : ℕ) : ℤ) < N := by exact_mod_cast big
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd d
  apply abs_lt.mpr
  constructor
  · nlinarith [sq_nonneg (x i + y j), sq_nonneg (y i - x j)]
  · nlinarith [sq_nonneg (x i - y j), sq_nonneg (y i + x j)]

theorem Critical.compatible_pair (c : Critical N h U)
    (big : h ^ 2 + (h - 1) ^ 2 < N) : Compatible N h U := by
  choose! x rep small using fun k hk => c.drop k hk
  refine ⟨x,rep,small,?_⟩
  intro k hk l hl i ik il j jk jl
  by_cases e : i = j
  · rw [e,mul_comm]
  exact pair_rigid big (rep k hk) (rep l hl) (small k hk) (small l hl)
    ik il jk jl (c.distinct (mem_erase.mp ik).2 (mem_erase.mp jk).2 e (rep k hk) ik jk)
    (c.distinct (mem_erase.mp il).2 (mem_erase.mp jl).2 e (rep l hl) il jl)

/-- Below the first four-point threshold, sufficiently large moduli
have Helly number three. The lower construction needs only h² + h < N. -/
theorem small_formula (one : 1 < N) (big : h ^ 2 + (h - 1) ^ 2 < N)
    (fit : cost N 2 ≤ h) (next : h < cost N 3) : HellyNumber N h 3 := by
  constructor
  · intro U c
    by_contra! gt
    obtain ⟨T,b,sz⟩ := c.upper_of_compatible one gt (c.compatible_pair big)
    exact next.not_ge (b.cost_le one (by decide) (by omega))
  have lower : 3 ≤ h := by
    unfold cost at fit
    rw [show (range 2).erase 0 = {1} by decide,prod_singleton] at fit
    have inf := infinite_eligible one
    have p := (Nat.nth_mem_of_infinite inf 0).1.two_le
    have lt := Nat.nth_strictMono inf (show 0 < 1 by decide)
    omega
  have bound : h ≤ (h - 1) ^ 2 := by
    have eq : h = (h - 1) + 1 := by omega
    nlinarith
  obtain ⟨T,b,sz⟩ := initial_budget one (by decide) fit
  obtain ⟨U,c,card⟩ := b.lower_aux one (by omega) (Or.inr (by omega))
  exact ⟨U,c,by omega⟩

end HellyNumbers
