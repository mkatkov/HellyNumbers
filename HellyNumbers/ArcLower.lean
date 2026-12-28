import HellyNumbers.Arc
import HellyNumbers.Formula

/-! # Sharp certificates for the single-prime interval

Use exponents 0, d, 2d to witness the three-point case and exponents
0, d+1 to witness the two-point case. The conversion to modular fits
is needed only on sets of powers of the first eligible prime.
-/

namespace HellyNumbers
open Finset

theorem power_lower {N h q d r : ℕ} (hq : 1 < q) (unit : q.Coprime N) (pos : 0 < d)
    (order : 2 * d < r)
    (bridge : ∀ (U : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ U, i = q ^ (f i)) →
      (Fits N h U ↔ ArcFit r d U (fun i => (f i : ℤ)))) :
    ∃ U, Critical N h U ∧ U.card = (if r ≤ 3 * d then 3 else 2) := by
  let f := fun i => (Nat.log q i : ℤ)
  have zero : f 1 = 0 := by simp [f]
  have units (i : ℕ) (e : i = q ^ Nat.log q i) : IsUnit (i : ZMod N) :=
    (ZMod.isUnit_iff_coprime ..).mpr (e.symm ▸ unit.pow_left (Nat.log q i))
  by_cases short : r ≤ 3 * d
  · rw [if_pos short]
    let b := q ^ d
    let c := q ^ (2 * d)
    have ab : 1 < b := Nat.one_lt_pow pos.ne' hq
    have bc : b < c := Nat.pow_lt_pow_right hq (by omega)
    have ac := ab.trans bc
    have powers (i) (hi : i ∈ ({1,b,c} : Finset ℕ)) : i = q ^ Nat.log q i := by
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [b,c,Nat.log_pow hq]
    obtain ⟨bad,left,right,outer⟩ := arc_three order short (f := f) (a := 1) (b := b) (c := c)
      zero (by simp [f,b,Nat.log_pow hq]) (by simp [f,c,Nat.log_pow hq])
    refine ⟨{1,b,c},⟨fun i hi => units i (powers i hi),
      fun fit => bad ((bridge _ (Nat.log q) powers).mp fit), ?_⟩,?_⟩
    · intro i hi
      apply (bridge _ (Nat.log q) (fun k hk => powers k (mem_of_mem_erase hk))).mpr
      simp only [mem_insert,mem_singleton] at hi
      change ArcFit r d _ f
      rcases hi with rfl | rfl | rfl
      · simpa [ab.ne,ac.ne] using right
      · simpa [erase_insert_of_ne ab.ne,bc.ne] using outer
      · simpa [erase_insert_of_ne ac.ne,erase_insert_of_ne bc.ne] using left
    simp [ab.ne,ac.ne,bc.ne]
  rw [if_neg short]
  let b := q ^ (d + 1)
  have ab : 1 < b := Nat.one_lt_pow (by omega) hq
  have powers (i) (hi : i ∈ ({1,b} : Finset ℕ)) : i = q ^ Nat.log q i := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [b,Nat.log_pow hq]
  have bad := arc_two pos (lt_of_not_ge short) (f := f) (a := 1) (b := b) zero
    (by simp [f,b,Nat.log_pow hq])
  refine ⟨{1,b},⟨fun i hi => units i (powers i hi),
    fun fit => bad ((bridge _ (Nat.log q) powers).mp fit), ?_⟩,by simp [ab.ne]⟩
  intro i hi
  apply (bridge _ (Nat.log q) (fun k hk => powers k (mem_of_mem_erase hk))).mpr
  have single (a : ℕ) : ArcFit r d {a} f := by
    refine ⟨f a, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact ⟨0, le_rfl, by omega, by simp⟩
  change ArcFit r d _ f
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · simpa [ab.ne] using single b
  simpa [erase_insert_of_ne ab.ne] using single 1

end HellyNumbers
