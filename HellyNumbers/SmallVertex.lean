import HellyNumbers.Overlap

/-! # Determinant bounds for two or three opposite pairs of vertices -/

namespace HellyNumbers.Overlap
open Finset

variable {x y : ℕ → ℤ} {V : Finset ℕ} {h : ℕ}

private theorem box_prod (sx : Small h V x) (sy : Small h V y)
    {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) : |x i * y j| ≤ (h : ℤ) ^ 2 := by
  rw [Int.abs_eq_natAbs,Int.natAbs_mul,sq]
  exact_mod_cast Nat.mul_le_mul (sx i hi) (sy j hj)

theorem covol_two (sx : Small h V x) (sy : Small h V y)
    (ind : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → x i * y j ≠ x j * y i) (card : V.card = 2) :
    covol x y V ≤ 2 * h ^ 2 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < V.card by omega)
  have d := covol_dvd_det (point_mem x y hi) (point_mem x y hj)
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (ind i hi j hj ne))) d).trans ?_
  have b : |x i * y j - x j * y i| ≤ 2 * (h : ℤ) ^ 2 := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (box_prod sx sy hi hj) (box_prod sx sy hj hi))
  rw [Int.abs_eq_natAbs] at b
  exact_mod_cast b

private theorem pair_sign (a b c : ℤ) : 0 ≤ a * b ∨ 0 ≤ a * c ∨ 0 ≤ b * c := by
  by_contra! neg
  have pos := mul_pos_of_neg_of_neg neg.1 neg.2.1
  rw [show a * b * (a * c) = a ^ 2 * (b * c) by ring] at pos
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) neg.2.2.le)

theorem covol_three (sx : Small h V x) (sy : Small h V y)
    (ind : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → x i * y j ≠ x j * y i) (card : V.card = 3) :
    covol x y V ≤ h ^ 2 := by
  have bound {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j)
      (sign : 0 ≤ x i * y i * (x j * y j)) : covol x y V ≤ h ^ 2 := by
    have d := covol_dvd_det (point_mem x y hi) (point_mem x y hj)
    refine (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (ind i hi j hj ne))) d).trans ?_
    have a := abs_le.mp (box_prod sx sy hi hj)
    have b := abs_le.mp (box_prod sx sy hj hi)
    rw [show x i * y i * (x j * y j) = x i * y j * (x j * y i) by ring] at sign
    have le : |x i * y j - x j * y i| ≤ (h : ℤ) ^ 2 := by
      rcases mul_nonneg_iff.mp sign with pos | neg <;> exact abs_le.mpr (by omega)
    rw [Int.abs_eq_natAbs] at le
    exact_mod_cast le
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp (show 2 < V.card by omega)
  rcases pair_sign (x i * y i) (x j * y j) (x k * y k) with a | b | c
  · exact bound hi hj ij a
  · exact bound hi hk ik b
  · exact bound hj hk jk c

end HellyNumbers.Overlap
