import HellyNumbers.Rigidity

/-! # Primitive signed lifts of modular families

The coordinates use the original labels. Taking absolute values removes individual
sign choices. This makes it possible to compare two lifts on each retained triple.
-/

namespace HellyNumbers
open Finset

/-- A primitive vector satisfying the size bounds of all single deletions. -/
structure PrimitiveLift (N h : ℕ) (U : Finset ℕ) (x : ℕ → ℤ) : Prop where
  unit : ∀ i ∈ U, IsUnit (i : ZMod N)
  rep : Represents N U x
  prim : U.gcd (fun i => (x i).natAbs) = 1
  large : ∃ i ∈ U, h < (x i).natAbs
  bound : ∀ k ∈ U, ∀ i ∈ U.erase k,
    (x i).natAbs ≤ h * (U.erase k).gcd (fun j => (x j).natAbs)
  distinct : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → |x i| ≠ |x j|

namespace PrimitiveLift
variable {N h : ℕ} {U : Finset ℕ} {x y : ℕ → ℤ}

theorem nonzero (p : PrimitiveLift N h U x) (one : 1 < N) {i : ℕ} (hi : i ∈ U) :
    x i ≠ 0 := by
  haveI : Fact (1 < N) := ⟨one⟩
  exact fun e => (p.rep.unit p.unit hi).ne_zero (by rw [e, Int.cast_zero])

private theorem outside (many : 4 ≤ U.card) (i j : ℕ) :
    ∃ k ∈ U, i ≠ k ∧ j ≠ k := by
  obtain ⟨k,hk,h⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset ℕ).card < U.card from lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert,mem_singleton,not_or] at h
  exact ⟨k,hk,Ne.symm h.1,Ne.symm h.2⟩

/-- Proportional integer vectors have the same ratio between any coordinate
and their collective gcd, even when one of the coordinates is zero. -/
theorem abs_eq_gcd_mul (p : PrimitiveLift N h U x)
    (prop : ∀ i ∈ U, ∀ j ∈ U, x i * y j = y i * x j) {i : ℕ} (hi : i ∈ U) :
    (y i).natAbs = (x i).natAbs * U.gcd (fun j => (y j).natAbs) := by
  have eq (j) (hj : j ∈ U) :
      (x i).natAbs * (y j).natAbs = (y i).natAbs * (x j).natAbs := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul,prop i hi j hj]
  have g := gcd_congr (show U = U from rfl) eq
  simpa [Finset.gcd_mul_left, p.prim] using g.symm

/-- The deletion gcds have disjoint prime supports. -/
theorem coprime (p : PrimitiveLift N h U x) {i j : ℕ} (ne : i ≠ j) :
    Nat.Coprime ((U.erase i).gcd (fun k => (x k).natAbs))
      ((U.erase j).gcd (fun k => (x k).natAbs)) := by
  apply Nat.dvd_one.mp
  rw [← p.prim]
  apply Finset.dvd_gcd
  intro k hk
  by_cases e : k = i
  · subst k
    exact dvd_trans (Nat.gcd_dvd_right ..) (gcd_dvd (mem_erase.mpr ⟨ne,hk⟩))
  exact dvd_trans (Nat.gcd_dvd_left ..) (gcd_dvd (mem_erase.mpr ⟨e,hk⟩))

/-- Finiteness bound on the parameters before reduction modulo N. -/
theorem le_sq (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    {k : ℕ} (hk : k ∈ U) : (x k).natAbs ≤ h ^ 2 := by
  obtain ⟨i,hi,ki,_⟩ := outside many k k
  obtain ⟨j,hj,kj,ij⟩ := outside many k i
  let d := fun i => (U.erase i).gcd (fun t => (x t).natAbs)
  have pos := Int.natAbs_pos.mpr (p.nonzero one hk)
  have ik := mem_erase.mpr ⟨ki,hk⟩
  have jk := mem_erase.mpr ⟨kj,hk⟩
  have dv : d i * d j ∣ (x k).natAbs :=
    (p.coprime ij).mul_dvd_of_dvd_of_dvd (gcd_dvd ik) (gcd_dvd jk)
  have di : d i ≤ h := Nat.le_of_mul_le_mul_right
    ((Nat.le_of_dvd pos dv).trans (p.bound _ hj k jk))
    (Nat.pos_of_dvd_of_pos (gcd_dvd jk) pos)
  rw [sq]
  exact (p.bound _ hi k ik).trans (Nat.mul_le_mul_left h di)

/-- Every deletion can be scaled down by a positive common divisor. -/
def Scalable (N h : ℕ) (U : Finset ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ k ∈ U, ∃ (d : ℤ) (w : ℕ → ℤ), d ≠ 0 ∧ Represents N (U.erase k) w ∧
    Small h (U.erase k) w ∧ ∀ i ∈ U.erase k, x i = d * w i

theorem scalable (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card) :
    Scalable N h U x := by
  intro k hk
  let d := (U.erase k).gcd (fun t => (x t).natAbs)
  obtain ⟨j,hj,kj,_⟩ := outside many k k
  have jk := mem_erase.mpr ⟨Ne.symm kj,hj⟩
  have pos : 0 < d := Nat.pos_of_dvd_of_pos (gcd_dvd jk)
    (Int.natAbs_pos.mpr (p.nonzero one hj))
  have dv (i) (hi : i ∈ U.erase k) : (d : ℤ) ∣ x i := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact gcd_dvd hi
  choose! w hw using dv
  have u := p.rep.unit p.unit hj
  rw [hw j jk,Int.cast_mul] at u
  have ud : IsUnit ((d : ℤ) : ZMod N) := isUnit_of_dvd_unit (dvd_mul_right ..) u
  obtain ⟨a,ua,ha⟩ := p.rep
  obtain ⟨v,hv⟩ := ud
  refine ⟨d,w,by omega,⟨↑(v⁻¹) * a, (v⁻¹).isUnit.mul ua, ?_⟩,?_,hw⟩
  · intro i hi
    apply v.isUnit.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
        hv, ← Int.cast_mul, ← hw _ hi, ha i (mem_erase.mp hi).2]
  intro i hi
  have le : (x i).natAbs ≤ h * d := p.bound k hk i hi
  rw [hw i hi, Int.natAbs_mul, Int.natAbs_natCast, mul_comm h] at le
  exact Nat.le_of_mul_le_mul_left le pos

/-- Rigidity on the deletion containing both coordinates compares all ratios. -/
theorem proportional (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    (big : h ^ 2 < N) (s : Scalable N h U y) :
    ∀ i ∈ U, ∀ j ∈ U, x i * y j = y i * x j := by
  intro i hi j hj
  obtain ⟨k,hk,ik,jk⟩ := outside many i j
  obtain ⟨d,w,_,r,b,e⟩ := p.scalable one many k hk
  obtain ⟨f,v,_,r',b',e'⟩ := s k hk
  have nz (a) (ha : a ∈ U.erase k) : w a ≠ 0 := by
    intro zero
    exact p.nonzero one (mem_erase.mp ha).2 (by rw [e _ ha, zero, mul_zero])
  have diff (a) (ha : a ∈ U.erase k) (c) (hc : c ∈ U.erase k) (ne : a ≠ c) :
      |w a| ≠ |w c| := by
    intro eq
    apply p.distinct a (mem_erase.mp ha).2 c (mem_erase.mp hc).2 ne
    rw [e _ ha, e _ hc, abs_mul, abs_mul, eq]
  have sz : 3 ≤ (U.erase k).card := by rw [card_erase_of_mem hk]; omega
  have ai := mem_erase.mpr ⟨ik,hi⟩
  have aj := mem_erase.mpr ⟨jk,hj⟩
  have eq := rigid big sz r r' b b' nz diff ai aj
  rw [e i ai, e' j aj, e' i ai, e j aj]
  linear_combination d * f * eq

theorem unique (p : PrimitiveLift N h U x) (q : PrimitiveLift N h U y)
    (one : 1 < N) (many : 4 ≤ U.card) (big : h ^ 2 < N) {i : ℕ} (hi : i ∈ U) :
    (x i).natAbs = (y i).natAbs := by
  have eq := p.abs_eq_gcd_mul (p.proportional one many big (q.scalable one many)) hi
  rw [q.prim, mul_one] at eq
  exact eq.symm

theorem critical (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    (big : h ^ 2 < N) : Critical N h U := by
  refine ⟨p.unit, ?_, ?_⟩
  · rintro ⟨y,r,b⟩
    have s : Scalable N h U y := by
      intro k _
      exact ⟨1,y,one_ne_zero,r.restrict (erase_subset ..),
        fun i hi => b i (mem_erase.mp hi).2, fun i _ => (one_mul _).symm⟩
    obtain ⟨i,hi,l⟩ := p.large
    haveI : Fact (1 < N) := ⟨one⟩
    have nz : y i ≠ 0 := fun e => (r.unit p.unit hi).ne_zero (by rw [e,Int.cast_zero])
    have pos : 0 < U.gcd (fun t => (y t).natAbs) :=
      Nat.pos_of_dvd_of_pos (gcd_dvd hi) (Int.natAbs_pos.mpr nz)
    have eq := p.abs_eq_gcd_mul (p.proportional one many big s) hi
    exact l.not_ge ((Nat.le_mul_of_pos_right _ pos).trans (eq.symm.le.trans (b i hi)))
  intro k hk
  obtain ⟨_,w,_,r,b,_⟩ := p.scalable one many k hk
  exact ⟨w,r,b⟩

end PrimitiveLift
end HellyNumbers
