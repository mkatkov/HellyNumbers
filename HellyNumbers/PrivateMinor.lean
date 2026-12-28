import HellyNumbers.Classification
import HellyNumbers.Primorial

/-! # A minor with a common coordinate divisor

The factor shared by a maximal coordinate and a second coordinate is a
unit modulo the modulus. It amplifies the divisibility of the determinant,
including for representations on just these two coordinates.
-/

namespace HellyNumbers

theorem privateMinor {N h : ℕ} {S : Finset ℕ} {x y : ℕ → ℤ} {s i Q P : ℕ}
    (a : Represents N S x) (b : Represents N S y) (small : Small h S y)
    (hs : s ∈ S) (hi : i ∈ S) (mx : (x i).natAbs ≤ (x s).natAbs)
    (unit : IsUnit (x s : ZMod N)) (pos : 0 < Q)
    (ds : Q ∣ (x s).natAbs) (di : Q ∣ (x i).natAbs)
    (size : (x s).natAbs * P ≤ h * Q) (big : 2 * h ^ 2 < N * P) :
    x s * y i = x i * y s := by
  have qs : (Q : ℤ) ∣ x s := Int.natAbs_dvd_natAbs.mp (by simpa using ds)
  have qi : (Q : ℤ) ∣ x i := Int.natAbs_dvd_natAbs.mp (by simpa using di)
  have cop : Q.Coprime N := by
    obtain ⟨z,hz⟩ := qs
    rw [hz,Int.cast_mul,Int.cast_natCast] at unit
    exact (ZMod.isUnit_iff_coprime ..).mp (isUnit_of_dvd_unit (dvd_mul_right ..) unit)
  let D := x s * y i - x i * y s
  have dn : (N : ℤ) ∣ D := by
    obtain ⟨a,_,ha⟩ := a
    obtain ⟨b,_,hb⟩ := b
    unfold D
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
        ha s hs,hb i hi,ha i hi,hb s hs]
    ring
  have dq : (Q : ℤ) ∣ D := dvd_sub (dvd_mul_of_dvd_left qs _) (dvd_mul_of_dvd_left qi _)
  have both : Q * N ∣ D.natAbs := cop.mul_dvd_of_dvd_of_dvd
    (by simpa using Int.natAbs_dvd_natAbs.mpr dq)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dn)
  have bound : D.natAbs ≤ 2 * ((x s).natAbs * h) := by
    have tri := abs_sub (x s * y i) (x i * y s)
    simp only [Int.abs_eq_natAbs,Int.natAbs_mul] at tri
    rw [two_mul]
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul le_rfl (small i hi))
      (Nat.mul_le_mul mx (small s hs)))
    unfold D
    exact_mod_cast tri
  by_contra ne
  have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) both
  apply (Nat.mul_lt_mul_of_pos_left big pos).not_ge
  calc
    Q * (N * P) = Q * N * P := by ring
    _ ≤ 2 * ((x s).natAbs * h) * P := Nat.mul_le_mul_right _ (lo.trans bound)
    _ = 2 * h * ((x s).natAbs * P) := by ring
    _ ≤ 2 * h * (h * Q) := Nat.mul_le_mul_left _ size
    _ = Q * (2 * h ^ 2) := by ring

end HellyNumbers
