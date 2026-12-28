import HellyNumbers.Formula

/-! # Exact constant in the cubic estimate and its arithmetic consequences -/

namespace HellyNumbers.Cubic
open Finset

private theorem step (v : ℕ) (hv : 4 ≤ v) : (v + 1) ^ 3 ≤ 2 * v ^ 3 := by
  have h := Nat.pow_le_pow_left (show 4 * (v + 1) ≤ 5 * v by omega) 3
  nlinarith

theorem vertex_growth {v s : ℕ} (hv : 4 ≤ v) (le : v ≤ s) :
    s ^ 3 ≤ v ^ 3 * 2 ^ (s - v) := by
  induction s, le using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    refine (step s (by omega)).trans ?_
    rw [show s + 1 - v = s - v + 1 by omega, pow_succ 2]
    nlinarith

theorem growth {s : ℕ} (hs : 3 ≤ s) : s ^ 3 ≤ 32 * 2 ^ (s - 3) := by
  by_cases h : 4 ≤ s
  · have b := vertex_growth (v := 4) (by decide) h
    rw [show s - 3 = s - 4 + 1 by omega, pow_succ 2]
    norm_num at b
    omega
  interval_cases s
  decide

/-- The two small vertex counts need separate determinant estimates. -/
theorem combine {s v δ N h : ℕ} (hs : 3 ≤ s) (hv : 2 ≤ v) (le : v ≤ s)
    (index : 2 ^ (s - v) * N ≤ δ) (polygon : v ^ 3 * δ ≤ 32 * h ^ 2)
    (two : v = 2 → δ ≤ 2 * h ^ 2) (three : v = 3 → δ ≤ h ^ 2) :
    s ^ 3 * N ≤ 32 * h ^ 2 := by
  by_cases big : 4 ≤ v
  · calc
      _ ≤ v ^ 3 * 2 ^ (s - v) * N := Nat.mul_le_mul_right _ (vertex_growth big le)
      _ ≤ v ^ 3 * δ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ index
      _ ≤ _ := polygon
  have b : 2 ^ (s - 3) * N ≤ h ^ 2 := by
    interval_cases v
    · rw [show s - 2 = s - 3 + 1 by omega,pow_succ] at index
      nlinarith [two rfl]
    · exact index.trans (three rfl)
  exact (Nat.mul_le_mul_right N (growth hs)).trans (by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 32 b)

theorem cost_growth {N j : ℕ} (one : 1 < N) (many : 3 ≤ j) :
    15 * 4 ^ (j - 3) ≤ cost N j := by
  have inf := infinite_eligible one
  let f := Nat.nth (eligible N)
  have strict : StrictMono f := Nat.nth_strictMono inf
  have p (i) : (f i).Prime := (Nat.nth_mem_of_infinite inf i).1
  have b0 := (p 0).two_le
  have b1 := strict (show 0 < 1 by decide)
  have b2 := strict (show 1 < 2 by decide)
  have five : 5 ≤ f 2 := by
    have ne : f 2 ≠ 4 := by
      intro e
      have a := p 2
      rw [e] at a
      exact (by decide : ¬ Nat.Prime 4) a
    omega
  induction j, many using Nat.le_induction with
  | base =>
    change 15 * 4 ^ (3 - 3) ≤ ∏ i ∈ (range 3).erase 0, f i
    rw [show (range 3).erase 0 = {1,2} by decide]
    simp
    nlinarith
  | succ j hj ih =>
    have e : (range (j + 1)).erase 0 = insert j ((range j).erase 0) := by
      ext; simp; omega
    have a : 4 ≤ f j := by have := strict (show 2 < j by omega); omega
    unfold cost at *
    rw [e,prod_insert (by simp),show j + 1 - 3 = j - 3 + 1 by omega,
      pow_succ,← mul_assoc,mul_comm _ 4]
    exact Nat.mul_le_mul a ih

theorem regime {N h j : ℕ} (one : 1 < N) (many : 3 ≤ j)
    (fit : cost N j ≤ h) (big : 32 * h ^ 2 < j ^ 3 * N) :
    h ^ 2 < 2 ^ (j - 3) * N ∧ 2 * h < N ∧ 6 * h ^ 3 < N ^ 2 := by
  let k := 2 ^ (j - 3)
  have b : h ^ 2 < k * N := by
    have b := big.trans_le (Nat.mul_le_mul_right N (growth many))
    dsimp [k]
    nlinarith
  have a : 15 * k ^ 2 ≤ h := by
    unfold k
    rw [← pow_mul, mul_comm (j - 3), pow_mul]
    exact (cost_growth one many).trans fit
  have pos : 0 < k := by unfold k; positivity
  have hp : 1 ≤ h := by nlinarith
  have z : 6 * h ^ 3 < N ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k ^ 2))
    calc
      _ ≤ h * h ^ 3 := by rw [← mul_assoc,mul_comm (k ^ 2)]; exact Nat.mul_le_mul_right _ (by omega)
      _ = (h ^ 2) ^ 2 := by ring
      _ < (k * N) ^ 2 := Nat.pow_lt_pow_left b (by decide)
      _ = _ := by ring
  refine ⟨b, ?_,z⟩
  by_contra! bad
  nlinarith [Nat.pow_le_pow_left bad 2, Nat.mul_le_mul_right (h ^ 2) hp]
end HellyNumbers.Cubic
