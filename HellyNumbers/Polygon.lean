import HellyNumbers.Overlap
import HellyNumbers.CubicBounds

/-! # The finite polygon bound for an ordered half-boundary -/

namespace HellyNumbers.Overlap
open Finset

private theorem tangent {p r n d a : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hn : 0 ≤ n) (hd : 0 ≤ d) (ha : d ≤ a * p ^ 2) :
    d * (3 * n ^ 2 * r - 2 * n ^ 3 * p) ≤ a * r ^ 3 := by
  apply le_of_mul_le_mul_right _ (show 0 < p ^ 2 by positivity)
  have good := mul_nonneg hd (mul_nonneg (sq_nonneg (r - n*p))
    (show 0 ≤ r + 2*n*p by positivity))
  linear_combination r ^ 3 * ha + good

/-- The equal-product special case of Hölder obtained from a supporting
line of the reciprocal square. -/
theorem cubic_sum {V : Finset ℕ} {p a : ℕ → ℝ} {d : ℝ}
    (ne : V.Nonempty) (hp : ∀ i ∈ V, 0 < p i) (hd : 0 ≤ d)
    (ha : ∀ i ∈ V, d ≤ a i * (p i) ^ 2) :
    (V.card : ℝ) ^ 3 * d ≤ (∑ i ∈ V, a i) * (∑ i ∈ V, p i) ^ 2 := by
  let n : ℝ := V.card
  let r := ∑ i ∈ V, p i
  have pos : 0 < r := sum_pos hp ne
  have upper := sum_le_sum fun i hi => tangent (hp i hi) pos.le
    (show 0 ≤ n by unfold n; positivity) hd (ha i hi)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul] at upper
  change d * (n * (3 * n ^ 2 * r) - 2 * n ^ 3 * r) ≤ _ at upper
  apply le_of_mul_le_mul_right _ pos
  change n ^ 3 * d * r ≤ (∑ i ∈ V, a i) * r ^ 2 * r
  linear_combination upper

noncomputable def length₁ (p : ℤ × ℤ) : ℝ := |(p.1 : ℝ)| + |(p.2 : ℝ)|

noncomputable def chord (p q : ℤ × ℤ) : ℝ :=
  max |(q.1 : ℝ) / length₁ q - (p.1 : ℝ) / length₁ p|
      |(q.2 : ℝ) / length₁ q - (p.2 : ℝ) / length₁ p|

theorem chord_area {p q : ℤ × ℤ} (hp : 0 < length₁ p) (hq : 0 < length₁ q) :
    ((p.1 * q.2 - q.1 * p.2).natAbs : ℝ) ≤
      chord p q * ((length₁ p + length₁ q) / 2) ^ 2 := by
  let r := length₁ p
  let s := length₁ q
  let u : ℝ := (q.1 : ℝ) / s - (p.1 : ℝ) / r
  let v : ℝ := (q.2 : ℝ) / s - (p.2 : ℝ) / r
  have c : 0 ≤ chord p q := (abs_nonneg u).trans (le_max_left _ _)
  have eq : (p.1 : ℝ) * q.2 - q.1 * p.2 =
      ((p.1 : ℝ) * v - p.2 * u) * s := by
    change 0 < r at hp
    change 0 < s at hq
    unfold u v
    field_simp
    ring
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub,
      Int.cast_mul, Int.cast_mul, eq, abs_mul, abs_of_pos (show 0 < s from hq)]
  calc
    _ ≤ (|(p.1 : ℝ) * v| + |(p.2 : ℝ) * u|) * s :=
      mul_le_mul_of_nonneg_right (abs_sub ..) hq.le
    _ ≤ (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * chord p q * s := by
      rw [abs_mul,abs_mul,add_mul _ _ (chord p q)]
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))) hq.le
    _ = chord p q * (r*s) := by rw [← mul_assoc,mul_comm (chord p q)]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by change r*s ≤ ((r+s)/2)^2; nlinarith [sq_nonneg (r-s)]) c

/-- The two lists are a half-turn of edges and their respective successors.
The total lengths and diamond chord sum isolate the ordering hypotheses. -/
structure Boundary (x y : ℕ → ℤ) (V I : Finset ℕ) (h : ℕ) where
  e : ℕ → ℤ × ℤ
  f : ℕ → ℤ × ℤ
  mem : ∀ i ∈ I, e i ∈ lattice x y V
  next_mem : ∀ i ∈ I, f i ∈ lattice x y V
  turns : ∀ i ∈ I, (e i).1 * (f i).2 ≠ (f i).1 * (e i).2
  length_pos : ∀ i ∈ I, 0 < length₁ (e i)
  next_pos : ∀ i ∈ I, 0 < length₁ (f i)
  width : (∑ i ∈ I, length₁ (e i)) ≤ 4 * h
  shift : (∑ i ∈ I, length₁ (f i)) = ∑ i ∈ I, length₁ (e i)
  angle : (∑ i ∈ I, chord (e i) (f i)) ≤ 2

variable {V I S U : Finset ℕ} {x y : ℕ → ℤ} {h N i j : ℕ}

theorem Boundary.polygon (b : Boundary x y V I h) (ne : I.Nonempty) :
    I.card ^ 3 * covol x y V ≤ 32 * h ^ 2 := by
  let p := fun i => (length₁ (b.e i) + length₁ (b.f i)) / 2
  have pos (i) (hi : i ∈ I) : 0 < p i :=
    half_pos (add_pos (b.length_pos i hi) (b.next_pos i hi))
  have w : (∑ i ∈ I, p i) ≤ 4 * h := by
    unfold p
    rw [← sum_div,sum_add_distrib,b.shift]
    linarith [b.width]
  have d (i) (hi : i ∈ I) :
      (covol x y V : ℝ) ≤ chord (b.e i) (b.f i) * (p i) ^ 2 := by
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (b.turns i hi)))
      (covol_dvd_det (b.mem i hi) (b.next_mem i hi))
    exact (Nat.cast_le.mpr le).trans (chord_area (b.length_pos i hi) (b.next_pos i hi))
  have upper := cubic_sum ne pos (by positivity) d
  have sq := pow_le_pow_left₀ (sum_pos pos ne).le w 2
  have result : (I.card : ℝ) ^ 3 * covol x y V ≤ 32 * (h : ℝ) ^ 2 := by
    exact upper.trans ((mul_le_mul b.angle sq (sq_nonneg _) (by norm_num)).trans_eq (by ring))
  exact_mod_cast result

end HellyNumbers.Overlap
