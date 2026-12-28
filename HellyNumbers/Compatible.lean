import HellyNumbers.Upper

/-! # Primitive lifts of compatible obstructions -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- Cancel the common gcd of the glued representatives. Its image modulo
the modulus is a unit since it divides a unit representative. -/
theorem Critical.primitive (c : Critical N h U) (one : 1 < N) (many : 4 ≤ U.card)
    (compat : Compatible N h U) :
    ∃ x : ℕ → ℤ, Represents N U x ∧ U.gcd (fun i => (x i).natAbs) = 1 ∧
      (∃ i ∈ U, h < (x i).natAbs) ∧ ∀ k ∈ U, ∀ i ∈ U.erase k,
      (x i).natAbs ≤ h * (U.erase k).gcd (fun j => (x j).natAbs) := by
  obtain ⟨z,rep,bounds⟩ := c.glue_of_compatible one many compat
  let f := fun i => (z i).natAbs
  let g := U.gcd f
  obtain ⟨k,hk,largest⟩ := exists_max_image U f (card_pos.mp (by omega))
  have large : h * g < f k := c.large rep hk largest
  have pos : 0 < g := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hk) (by omega : 0 < f k)
  have dv (i) (hi : i ∈ U) : (g : ℤ) ∣ z i := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd hi
  choose! x factor using dv
  have scale (i) (hi : i ∈ U) : f i = g * (x i).natAbs := by
    simp only [f,factor i hi,Int.natAbs_mul,Int.natAbs_natCast]
  have norm (n : ℕ) : normalize n = n := by simp
  have cancel {V : Finset ℕ} (sub : V ⊆ U) :
      V.gcd f = g * V.gcd (fun j => (x j).natAbs) := by
    have e := gcd_congr (show V = V from rfl) (fun i hi => scale i (sub hi))
    simpa only [Finset.gcd_mul_left,norm] using e
  refine ⟨x,?_,?_,⟨k,hk,?_⟩,?_⟩
  · have unit := rep.unit c.unit hk
    rw [factor k hk,Int.cast_mul,Int.cast_natCast] at unit
    have ug : IsUnit (g : ZMod N) := isUnit_of_dvd_unit (dvd_mul_right ..) unit
    obtain ⟨a,ha,ea⟩ := rep
    obtain ⟨v,hv⟩ := ug
    refine ⟨↑(v⁻¹) * a,(v⁻¹).isUnit.mul ha,fun i hi => ?_⟩
    apply (show IsUnit (g : ZMod N) from ⟨v,hv⟩).mul_left_cancel
    rw [← Int.cast_natCast (R := ZMod N) g,← Int.cast_mul,← factor i hi,ea i hi,
        Int.cast_natCast,← mul_assoc,← mul_assoc,← hv,Units.mul_inv,one_mul]
  · apply Nat.eq_of_mul_eq_mul_left pos
    rw [← cancel (Subset.refl U),mul_one]
  · rw [scale k hk,mul_comm h] at large
    exact lt_of_mul_lt_mul_left large (Nat.zero_le _)
  intro l hl i hi
  have le : f i ≤ h * (U.erase l).gcd f := bounds l hl i hi
  rw [scale i (mem_erase.mp hi).2,cancel (erase_subset ..),mul_left_comm h] at le
  exact Nat.le_of_mul_le_mul_left le pos

end HellyNumbers
