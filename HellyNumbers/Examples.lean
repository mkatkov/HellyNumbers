import HellyNumbers.Square
-- Minimal examples and complete small-prime bounds for arbitrary signed residue sets.

/-! # Sharp examples for small primes

These statements concern arbitrary unit residues modulo p². -/

namespace HellyNumbers.Square

open Finset

/-- An inclusion-minimal obstruction to compression. -/
def Critical (p : ℕ) (U : Finset ℕ) : Prop :=
  (∀ a, ¬ Fits p U a) ∧ ∀ i ∈ U, ∃ a, Fits p (U.erase i) a

private def test (p : ℕ) (U : Finset ℕ) (a : ℕ) :=
  decide (¬ p ∣ a ∧ ∀ u ∈ U, min (a * u % (p ^ 2)) (p ^ 2 - a * u % (p ^ 2)) < p)

private theorem test_iff {p : ℕ} [Fact p.Prime] (U : Finset ℕ) (a : ℕ) :
    test p U a = true ↔ Fits p U a := by
  simp only [test, decide_eq_true_eq, Fits, shortLift, Int.abs_eq_natAbs,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast, Int.ofNat_lt]

private theorem check {p : ℕ} [Fact p.Prime] {U : Finset ℕ} (A : Finset ℕ)
    (none : ∀ a : Fin (p ^ 2), test p U a = false)
    (drop : ∀ i ∈ U, ∃ a ∈ A, test p (U.erase i) a = true) : Critical p U := by
  constructor
  · intro a ha
    have hp := (Fact.out : p.Prime).pos
    have h : Fits p U (a % p ^ 2) := by
      refine ⟨?_, ?_⟩
      · rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide))]
        exact mt Nat.dvd_of_mod_eq_zero ha.1
      intro u hu
      simpa [shortLift] using ha.2 u hu
    have hit := (test_iff U _).mpr h
    have miss : test p U (a % p ^ 2) = false := none ⟨_, Nat.mod_lt _ (by positivity)⟩
    simp [hit] at miss
  intro i hi
  obtain ⟨a, _, ok⟩ := drop i hi
  exact ⟨a, (test_iff _ _).mp ok⟩

theorem critical_three : Critical 3 {1, 2, 4} := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply check {4, 2, 1} <;> decide +kernel

theorem critical_five : Critical 5 {1, 2, 6} := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply check {12, 4, 1} <;> decide +kernel

theorem critical_seven : Critical 7 {1, 2, 8} := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply check {24, 6, 1} <;> decide +kernel

theorem critical_eleven : Critical 11 {1, 2, 26, 28} := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply check {56, 9, 4, 5} <;> decide +kernel

theorem critical_thirteen : Critical 13 {1, 2, 29, 70} := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply check {82, 12, 5, 6} <;> decide +kernel

theorem critical_seventeen : Critical 17 {30, 15, 10, 6} := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply check {1, 145, 193, 58} <;> decide +kernel

theorem critical_nineteen : Critical 19 {30, 15, 10, 6} := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply check {1, 181, 241, 289} <;> decide +kernel

theorem critical_twenty_three : Critical 23 {30, 15, 10, 6} := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply check {1, 265, 353, 106} <;> decide +kernel

end HellyNumbers.Square

/-! # Three signed residues suffice through seven

If a critical set contains four rows, compress after deleting one.
In those coordinates the remaining three must each admit an independent
deletion while the fourth row comes back. The finite test excludes this
for p = 3, 5 and 7. -/

namespace HellyNumbers.Square

open Finset

private def inside (p a x : ℕ) : Bool :=
  let z := a * x % (p ^ 2)
  decide (min z (p ^ 2 - z) < p)

private def switch (p x y z t : ℕ) : Bool :=
  (List.range (p ^ 2)).any fun a =>
    inside p a x && inside p a y && !inside p a z && inside p a t

private def triple (p x y z t : ℕ) : Bool :=
  switch p x y z t && switch p x z y t && switch p y z x t

private def screen (p x y z : ℕ) : Bool :=
  !triple p x y z 0 || (List.range (p ^ 2)).all fun t =>
    inside p 1 t || !triple p x y z t

private theorem checked {p : ℕ} (prime : p = 3 ∨ p = 5 ∨ p = 7) :
    ∀ x y z : Fin p, screen p x y z = true := by
  rcases prime with rfl|rfl|rfl <;> decide +kernel

variable {p a b c : ℕ} [Fact p.Prime] {U : Finset ℕ}

private theorem normalized_inside (eq : (a : ZMod (p ^ 2)) * c = b) (u : ℕ) :
    inside p a (shortLift p c u).natAbs = true ↔ |shortLift p b u| < (p : ℤ) := by
  have basic (x : ℕ) : inside p a x = true ↔ |shortLift p a x| < (p : ℤ) := by
    simp only [inside, decide_eq_true_eq, shortLift, Int.abs_eq_natAbs,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast, Int.ofNat_lt]
  have he : |shortLift p a (shortLift p c u).natAbs| = |shortLift p b u| := by
    simp only [shortLift, ZMod.abs_valMinAbs_eq_abs_valMinAbs, Nat.cast_mul,
      ZMod.natCast_natAbs_valMinAbs]
    split
    · exact Or.inl (by rw [← mul_assoc, eq])
    exact Or.inr (by rw [mul_neg, ← mul_assoc, eq])
  rw [basic, he]

omit [Fact p.Prime] in
private theorem miss (crit : Critical p U) (i : ℕ) (fit : Fits p (U.erase i) c) :
    ¬ |shortLift p c i| < (p : ℤ) := by
  intro h
  apply crit.1 c
  refine ⟨fit.1, fun k hk => ?_⟩
  by_cases e : k = i
  · exact e.symm ▸ h
  exact fit.2 k (mem_erase.mpr ⟨e, hk⟩)

private theorem flip (crit : Critical p U) (hc : ¬ p ∣ c)
    {x y z t : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (ht : t ∈ U)
    (xz : x ≠ z) (yz : y ≠ z) (tz : t ≠ z) :
    let f := fun u => (shortLift p c u).natAbs
    switch p (f x) (f y) (f z) 0 = true ∧ switch p (f x) (f y) (f z) (f t) = true := by
  obtain ⟨b, fb⟩ := crit.2 z hz
  let a := ((b : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))⁻¹).val
  have le : a < p ^ 2 := ZMod.val_lt _
  have eq : (a : ZMod (p ^ 2)) * c = b := by
    rw [show a = _ from rfl, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (c : ZMod (p ^ 2)),
      ZMod.coe_mul_inv_eq_one _ (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hc).pow_left 2).symm,
      mul_one]
  have good (i) (hi : i ∈ U) (ne : i ≠ z) :=
    (normalized_inside eq i).mpr (fb.2 i (mem_erase.mpr ⟨ne, hi⟩))
  have bad := mt (normalized_inside eq z).mp (miss crit z fb)
  simp only [switch, List.any_eq_true, List.mem_range]
  constructor <;> refine ⟨a, le, ?_⟩ <;>
    simp [good x hx xz, good y hy yz, bad, good t ht tz, show inside p a 0 = true by
      simp [inside, (Fact.out : p.Prime).pos]]

/-- No inclusion-minimal obstruction at three, five or seven needs a
fourth residue, even without assuming all the residues are units. -/
theorem critical_le_three (prime : p = 3 ∨ p = 5 ∨ p = 7) (crit : Critical p U) :
    U.card ≤ 3 := by
  by_contra! h
  obtain ⟨x, y, z, t, hx, hy, hz, ht, xy, xz, xt, yz, yt, zt⟩ := three_lt_card_iff.mp h
  obtain ⟨c, fc⟩ := crit.2 t ht
  let f := fun i => (shortLift p c i).natAbs
  have small (i) (hi : i ∈ U) (ne : i ≠ t) : f i < p := by
    have lt := fc.2 i (mem_erase.mpr ⟨ne, hi⟩)
    rw [Int.abs_eq_natAbs] at lt
    exact_mod_cast lt
  have big : ¬ inside p 1 (f t) = true :=
    mt (normalized_inside (a := 1) (c := c) (b := c) (by simp) t).mp (miss crit t fc)
  have ta : f t < p ^ 2 := (ZMod.natAbs_valMinAbs_le _).trans_lt
    (Nat.div_lt_self (by have := (Fact.out : p.Prime).pos; positivity) (by decide))
  have A := flip crit fc.1 hx hy hz ht xz yz zt.symm
  have B := flip crit fc.1 hx hz hy ht xy yz.symm yt.symm
  have C := flip crit fc.1 hy hz hx ht xy.symm xz.symm xt.symm
  have rule : screen p (f x) (f y) (f z) = true :=
    checked prime ⟨_, small x hx xt⟩ ⟨_, small y hy yt⟩ ⟨_, small z hz zt⟩
  have R : triple p (f x) (f y) (f z) 0 = true := by simp [triple, f, A.1, B.1, C.1]
  have T : triple p (f x) (f y) (f z) (f t) = true := by simp [triple, f, A.2, B.2, C.2]
  simp only [screen, R, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at rule
  specialize rule (f t) ta
  simp [T, big] at rule

end HellyNumbers.Square

namespace HellyNumbers.Square
open Finset

variable {p : ℕ} [Fact p.Prime] {U : Finset ℕ}

omit [Fact p.Prime] in
theorem Critical.separated (crit : Critical p U) : Separated p U := by
  intro u hu v hv h
  by_contra diff
  obtain ⟨a,ha,ok⟩ := crit.2 u hu
  apply crit.1 a
  refine ⟨ha,fun i hi => ?_⟩
  by_cases eq : i = u
  · subst i
    have same : |shortLift p a u| = |shortLift p a v| := by
      rw [shortLift,shortLift,ZMod.abs_valMinAbs_eq_abs_valMinAbs,
        Nat.cast_mul,Nat.cast_mul,← mul_neg]
      exact h.imp (congrArg ((a : ZMod (p ^ 2)) * ·)) (congrArg ((a : ZMod (p ^ 2)) * ·))
    rw [same]
    exact ok v (mem_erase.mpr ⟨Ne.symm diff,hv⟩)
  exact ok i (mem_erase.mpr ⟨eq,hi⟩)

theorem critical_le_four (hp : p ≤ 23) (units : ∀ u ∈ U, u < p ^ 2 ∧ ¬ p ∣ u)
    (crit : Critical p U) : U.card ≤ 4 := by
  by_contra! big
  obtain ⟨n,_,lt,le⟩ := minimal_divisors (fun _ hi => (units _ hi).2) crit.separated
    (by omega) crit.1 crit.2
  have check : ∀ n : Fin 23, n.val.divisors.card < 8 := by decide
  have h : n.divisors.card < 8 := check ⟨n,by omega⟩
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 ≤ U.card - 2)).trans le)

/-- Largest size of an inclusion-minimal non-fitting family of unit residues. -/
def HellyNumber (p m : ℕ) : Prop :=
  (∀ V : Finset ℕ, (∀ u ∈ V, u < p ^ 2 ∧ ¬ p ∣ u) → Critical p V → V.card ≤ m) ∧
  ∃ V : Finset ℕ, (∀ u ∈ V, u < p ^ 2 ∧ ¬ p ∣ u) ∧ Critical p V ∧ V.card = m

theorem helly_three (prime : p = 3 ∨ p = 5 ∨ p = 7) : HellyNumber p 3 := by
  refine ⟨fun _ _ => critical_le_three prime,?_⟩
  rcases prime with rfl|rfl|rfl
  · exact ⟨_,by decide,critical_three,by decide⟩
  · exact ⟨_,by decide,critical_five,by decide⟩
  · exact ⟨_,by decide,critical_seven,by decide⟩

theorem helly_four (prime : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) :
    HellyNumber p 4 := by
  refine ⟨fun _ => critical_le_four (by omega),?_⟩
  rcases prime with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by decide,critical_eleven,by decide⟩
  · exact ⟨_,by decide,critical_thirteen,by decide⟩
  · exact ⟨_,by decide,critical_seventeen,by decide⟩
  · exact ⟨_,by decide,critical_nineteen,by decide⟩
  · exact ⟨_,by decide,critical_twenty_three,by decide⟩

end HellyNumbers.Square
