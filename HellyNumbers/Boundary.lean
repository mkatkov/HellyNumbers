import HellyNumbers.Formula

/-! # A five-element obstruction outside the range of the product formula -/

namespace HellyNumbers
open Finset

def test (N h a : ℕ) (U : Finset ℕ) : Bool :=
  decide (a.Coprime N ∧ ∀ u ∈ U, min (a * u % N) (N - a * u % N) ≤ h)

theorem fits_test {N h : ℕ} [NeZero N] {U : Finset ℕ} (big : 2 * h < N) :
    Fits N h U ↔ ∃ a : Fin N, test N h a U = true := by
  have spec (a : ℕ) : test N h a U = true ↔
      IsUnit (a : ZMod N) ∧ ∀ u ∈ U, ((a : ZMod N) * u).valMinAbs.natAbs ≤ h := by
    simp only [test,decide_eq_true_eq,ZMod.isUnit_iff_coprime,
      ZMod.valMinAbs_natAbs_eq_min,← Nat.cast_mul,ZMod.val_natCast]
  constructor
  · rintro ⟨x,⟨a,ha,e⟩,s⟩
    refine ⟨⟨a.val,a.val_lt⟩,(spec a.val).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    refine ⟨ha,fun i hi => ?_⟩
    have b := s i hi
    rw [(ZMod.valMinAbs_spec _ (x i)).mpr ⟨(e i hi).symm,by
      rw [Set.mem_Ioc]; omega⟩]
    exact b
  rintro ⟨a,ok⟩
  obtain ⟨unit,s⟩ := (spec _).mp ok
  exact ⟨_,⟨_,unit,fun i _ => ZMod.coe_valMinAbs ((a.val : ZMod N) * (i : ZMod N))⟩,s⟩

/-- Executable feasibility, using only natural arithmetic on residue classes. -/
def fitsDecidable {N h : ℕ} [NeZero N] (big : 2 * h < N) (U : Finset ℕ) :
    Decidable (Fits N h U) :=
  decidable_of_iff _ (fits_test big).symm

/-- A direct executable decision procedure for a proposed obstruction.
Install locally to avoid ambiguity about the modulus bound. -/
def criticalDecidable {N h : ℕ} [NeZero N] (big : 2 * h < N) (U : Finset ℕ) :
    Decidable (Critical N h U) := by
  letI : ∀ V, Decidable (Fits N h V) := fitsDecidable big
  exact decidable_of_iff ((∀ i ∈ U, i.Coprime N) ∧ ¬ Fits N h U ∧
    ∀ i ∈ U, Fits N h (U.erase i))
    ⟨fun ⟨unit,bad,drop⟩ => ⟨fun i hi => (ZMod.isUnit_iff_coprime ..).mpr (unit i hi),
       bad,drop⟩,fun c => ⟨fun i hi => (ZMod.isUnit_iff_coprime ..).mp (c.unit i hi),c.bad,c.drop⟩⟩

theorem critical_127 : Critical 127 15 {1,2,19,38,40} := by
  constructor
  · simp only [ZMod.isUnit_iff_coprime]; decide +kernel
  · rw [fits_test (by decide)]
    decide +kernel
  · have check : ∀ i ∈ ({1,2,19,38,40} : Finset ℕ),
        ∃ a ∈ ({60,13,3,6,7} : Finset ℕ),
          a < 127 ∧ test 127 15 a (({1,2,19,38,40} : Finset ℕ).erase i) = true := by decide +kernel
    intro i hi
    obtain ⟨a,_,lt,ok⟩ := check i hi
    exact (fits_test (by decide)).mpr ⟨⟨a,lt⟩,ok⟩

theorem failure_127 : ¬ HellyNumber 127 15 4 := by
  intro H
  exact (by decide : ¬ ({1,2,19,38,40} : Finset ℕ).card ≤ 4) (H.1 _ critical_127)

end HellyNumbers
