import HellyNumbers.Formula

/-! # The ordinary primorial formula for intervals consisting of units -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- Product of the first j primes, indexed by count. -/
noncomputable def firstProduct (j : ℕ) : ℕ := ∏ i ∈ range j, Nat.nth Nat.Prime i

private theorem cost_iff {j : ℕ} (pos : 0 < j) (one : 1 < N)
    (units : ∀ q, Nat.Prime q → q ≤ h → q.Coprime N) :
    cost N j ≤ h ↔ firstProduct j ≤ 2 * h := by
  classical
  have all := Nat.infinite_setOf_prime
  have inf := infinite_eligible one
  let S := (range j).erase 0
  have form : firstProduct j = 2 * ∏ i ∈ S, Nat.nth Nat.Prime i := by
    unfold firstProduct
    rw [← prod_erase_mul _ _ (mem_range.mpr pos : 0 ∈ range j),
      Nat.nth_prime_zero_eq_two,mul_comm]
  rw [form,Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  constructor
  · intro fit
    refine le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) ?_) fit
    intro i _
    let t := Nat.nth (eligible N) i
    have lo : i ≤ Nat.count Nat.Prime t :=
      (Nat.count_nth_of_infinite inf i).ge.trans
        (Nat.count_mono_left (fun _ _ hq => hq.1))
    exact ((Nat.nth_le_nth all).mpr lo).trans_eq
      (Nat.nth_count (Nat.nth_mem_of_infinite inf i).1)
  intro fit
  refine le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) ?_) fit
  intro i hi
  let t := Nat.nth Nat.Prime i
  have tp := Nat.nth_mem_of_infinite all i
  have small : t ≤ h := (Nat.le_of_dvd
    (prod_pos (fun k (_ : k ∈ S) => (Nat.nth_mem_of_infinite all k).pos))
    (dvd_prod_of_mem (Nat.nth Nat.Prime) hi)).trans fit
  have lo : i ≤ Nat.count (eligible N) t :=
    (Nat.count_nth_of_infinite all i).ge.trans
      (Nat.count_mono_left (fun q lt hq => ⟨hq,units q hq (lt.le.trans small)⟩))
  exact ((Nat.nth_le_nth inf).mpr lo).trans_eq
    (Nat.nth_count (show eligible N t from ⟨tp,units _ tp small⟩))

/-- If P_j ≤ 2h < P_{j+1}, the exact Helly number is j+1. -/
theorem primorial_formula {j : ℕ} (size : 15 ≤ h) (big : h ^ 2 < N)
    (units : ∀ q, Nat.Prime q → q ≤ h → q.Coprime N)
    (lower : firstProduct j ≤ 2 * h) (upper : 2 * h < firstProduct (j + 1)) :
    HellyNumber N h (j + 1) := by
  have one : 1 < N := by nlinarith
  have many : 3 ≤ j := by
    by_contra! lt
    interval_cases j <;> norm_num [firstProduct,prod_range_succ,Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five] at upper <;> omega
  exact exact_formula one big many ((cost_iff (by omega) one units).mpr lower)
    (lt_of_not_ge fun fit => upper.not_ge ((cost_iff (by omega) one units).mp fit))

end HellyNumbers
