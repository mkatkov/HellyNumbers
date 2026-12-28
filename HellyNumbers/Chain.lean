import HellyNumbers.Polygon

/-! # Half-boundary estimates from a strictly concave monotone chain -/

namespace HellyNumbers.Overlap
open Finset

def edge (p : ℕ → ℤ × ℤ) (i : ℕ) := p (i + 1) - p i

private noncomputable def level (e : ℤ × ℤ) : ℝ := (e.2 : ℝ) / length₁ e

private theorem len_pos {e : ℤ × ℤ} (h : 0 < e.1) : 0 < length₁ e := by
  unfold length₁
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast h.ne')) (abs_nonneg _)

private theorem coord {e : ℤ × ℤ} (h : 0 < e.1) :
    (e.1 : ℝ) / length₁ e = 1 - |level e| := by
  have l := len_pos h
  have g : (0 : ℝ) < e.1 := by exact_mod_cast h
  unfold level
  rw [abs_div,abs_of_pos l,eq_sub_iff_add_eq,← add_div,div_eq_one_iff_eq l.ne']
  simp [length₁,abs_of_pos g]

private theorem bounded {e : ℤ × ℤ} (h : 0 < e.1) : |level e| ≤ 1 := by
  have pos := div_pos (show (0 : ℝ) < e.1 by exact_mod_cast h) (len_pos h)
  rw [coord h] at pos
  linarith

private theorem level_lt {e f : ℤ × ℤ} (he : 0 < e.1) (hf : 0 < f.1)
    (turn : e.1 * f.2 < f.1 * e.2) : level f < level e := by
  rw [level,level,div_lt_div_iff₀ (len_pos hf) (len_pos he)]
  have t : (e.1 : ℝ) * f.2 < f.1 * (e.2 : ℝ) := by exact_mod_cast turn
  have pe : (0 : ℝ) < e.1 := by exact_mod_cast he
  have pf : (0 : ℝ) < f.1 := by exact_mod_cast hf
  simp only [length₁,abs_of_pos pe,abs_of_pos pf]
  rcases le_total 0 (e.2 : ℝ) with a|a <;> rcases le_total 0 (f.2 : ℝ) with b|b
  · rw [abs_of_nonneg a,abs_of_nonneg b]; linarith
  · rw [abs_of_nonneg a,abs_of_nonpos b]; nlinarith
  · exact False.elim (t.not_ge ((mul_nonpos_of_nonneg_of_nonpos pf.le a).trans
      (mul_nonneg pe.le b)))
  · rw [abs_of_nonpos a,abs_of_nonpos b]; linarith

private theorem chord_step {e f : ℤ × ℤ} (he : 0 < e.1) (hf : 0 < f.1)
    (turn : e.1 * f.2 < f.1 * e.2) : chord e f ≤ level e - level f := by
  have lt := level_lt he hf turn
  unfold chord
  rw [coord he,coord hf]
  change max _ |level f - level e| ≤ _
  rw [sub_sub_sub_cancel_left,abs_of_neg (sub_neg.mpr lt)]
  exact max_le ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq (abs_of_pos (sub_pos.mpr lt)))
    (by linarith)

private theorem chord_end {e f : ℤ × ℤ} (he : 0 < e.1) (hf : 0 < f.1) :
    chord e (-f) ≤ 2 - (level f - level e) := by
  have a := bounded he
  have b := bounded hf
  have len : length₁ (-f) = length₁ f := by simp [length₁]
  unfold chord
  simp only [len,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_div,coord hf,coord he]
  change max _ |-(level f) - level e| ≤ _
  have low := (abs_le.mp a).1
  have up := (abs_le.mp b).2
  have a1 := le_abs_self (level f)
  have a2 := neg_le_abs (level e)
  exact max_le (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))

variable {p : ℕ → ℤ × ℤ} {h n : ℕ}

private theorem y_variation (box : ∀ i ≤ n, |(p i).2| ≤ (h : ℤ))
    (inc : ∀ i < n, 0 < (edge p i).1)
    (dec : ∀ i < n - 1, (edge p i).1 * (edge p (i + 1)).2 < (edge p (i + 1)).1 * (edge p i).2)
    (m : ℕ) (hm : m ≤ n) :
    (∑ i ∈ range m, |(edge p i).2|) ≤ 2 * (h : ℤ) - (p 0).2 - (p m).2 ∧
    (m < n → 0 ≤ (edge p m).2 →
      (∑ i ∈ range m, |(edge p i).2|) = (p m).2 - (p 0).2) := by
  induction m with
  | zero =>
    have b := (abs_le.mp (box 0 hm)).2
    simp
    omega
  | succ m ih =>
    obtain ⟨bd,eq⟩ := ih (by omega)
    rw [sum_range_succ]
    have b := (abs_le.mp (box (m+1) hm)).2
    have dy : (edge p m).2 = (p (m+1)).2 - (p m).2 := rfl
    by_cases pos : 0 ≤ (edge p m).2
    · rw [abs_of_nonneg pos,eq hm pos]
      omega
    rw [abs_of_neg (not_le.mp pos)]
    refine ⟨by omega,?_⟩
    intro lt next
    exact False.elim ((dec m (by omega)).not_ge
      ((mul_nonpos_of_nonneg_of_nonpos (inc _ lt).le (by omega)).trans
        (mul_nonneg (inc m hm).le next)))

private theorem width (box : ∀ i ≤ n, |(p i).1| ≤ (h : ℤ) ∧ |(p i).2| ≤ (h : ℤ))
    (close : p n = -p 0) (inc : ∀ i < n, 0 < (edge p i).1)
    (dec : ∀ i < n - 1, (edge p i).1 * (edge p (i + 1)).2 < (edge p (i + 1)).1 * (edge p i).2) :
    (∑ i ∈ range n, length₁ (edge p i)) ≤ 4 * h := by
  have yy := (y_variation (fun i hi => (box i hi).2) inc dec n le_rfl).1
  have xx : (∑ i ∈ range n, |(edge p i).1|) = (p n).1 - (p 0).1 := by
    refine (sum_congr rfl ?_).trans (sum_range_sub (fun i => (p i).1) n)
    exact fun i hi => abs_of_pos (inc i (mem_range.mp hi))
  have bd : (∑ i ∈ range n, |(edge p i).1|) + (∑ i ∈ range n, |(edge p i).2|) ≤ 4 * (h : ℤ) := by
    rw [close,Prod.snd_neg] at yy
    rw [xx]
    have u := (abs_le.mp (box n le_rfl).1).2
    have v := (abs_le.mp (box 0 (Nat.zero_le _)).1).1
    omega
  unfold length₁
  rw [sum_add_distrib]
  exact_mod_cast bd

private theorem end_turn {m : ℕ} (hm : 1 ≤ m)
    (inc : ∀ i ≤ m, 0 < (edge p i).1)
    (dec : ∀ i < m, (edge p i).1 * (edge p (i + 1)).2 < (edge p (i + 1)).1 * (edge p i).2) :
    (edge p 0).1 * (edge p m).2 < (edge p m).1 * (edge p 0).2 := by
  let r (i : ℕ) := ((edge p i).2 : ℝ) / (edge p i).1
  have pos i (hi : i ≤ m) : (0 : ℝ) < (edge p i).1 := by exact_mod_cast inc i hi
  have lt i (hi : i < m) : r (i + 1) < r i := by
    apply (div_lt_div_iff₀ (pos _ hi) (pos _ hi.le)).mpr
    rw [mul_comm, mul_comm (↑(edge p i).2 : ℝ)]
    exact_mod_cast dec i hi
  have res (i) (a : 1 ≤ i) (b : i ≤ m) : r i < r 0 := by
    induction i, a using Nat.le_induction with
    | base => exact lt 0 hm
    | succ i hi ih => exact (lt i b).trans (ih (by omega))
  have l := (div_lt_div_iff₀ (pos _ le_rfl) (pos 0 (by omega))).mp (res _ hm le_rfl)
  rw [mul_comm,mul_comm (↑(edge p 0).2 : ℝ)] at l
  exact_mod_cast l

variable {V : Finset ℕ} {x y : ℕ → ℤ}

/-- All geometric input here consists of ordered points with decreasing
slopes on one half-boundary and opposite endpoints. -/
theorem chain_polygon (p : ℕ → ℤ × ℤ) (hn : 2 ≤ n)
    (mem : ∀ i ≤ n, p i ∈ lattice x y V)
    (box : ∀ i ≤ n, |(p i).1| ≤ (h : ℤ) ∧ |(p i).2| ≤ (h : ℤ))
    (close : p n = -p 0)
    (inc : ∀ i < n, (p i).1 < (p (i + 1)).1)
    (dec : ∀ i < n - 1, (edge p i).1 * (edge p (i + 1)).2 < (edge p (i + 1)).1 * (edge p i).2) :
    n ^ 3 * covol x y V ≤ 32 * h ^ 2 := by
  obtain _ | m := n
  · omega
  rw [Nat.add_sub_cancel] at dec
  have pos i (hi : i < m + 1) : 0 < (edge p i).1 := sub_pos.mpr (inc i hi)
  have em i (hi : i < m + 1) : edge p i ∈ lattice x y V :=
    Submodule.sub_mem _ (mem _ hi) (mem _ hi.le)
  let f (i : ℕ) := if i < m then edge p (i + 1) else -edge p 0
  have shift (i) (hi : i ∈ range m) : f i = edge p (i + 1) := if_pos (mem_range.mp hi)
  have last : f m = -edge p 0 := if_neg (lt_irrefl m)
  have h0 : 0 < (edge p 0).1 := pos 0 (by omega)
  have neg : length₁ (-edge p 0) = length₁ (edge p 0) := by simp [length₁]
  suffices Nonempty (Boundary x y V (range (m+1)) h) by
    obtain ⟨b⟩ := this
    simpa using b.polygon (nonempty_range_iff.mpr (by omega))
  refine ⟨⟨edge p,f,fun i hi => em i (mem_range.mp hi),?_,?_,
    fun i hi => len_pos (pos i (mem_range.mp hi)),?_,width box close pos dec,?_,?_⟩⟩
  · intro i hi
    by_cases ht : i < m
    · rw [shift i (mem_range.mpr ht)]
      exact em _ (by omega)
    simp [f,ht,Submodule.neg_mem _ (em 0 (by omega))]
  · intro i hi
    by_cases ht : i < m
    · rw [shift i (mem_range.mpr ht)]
      exact (dec i ht).ne
    have ilt := mem_range.mp hi
    obtain rfl : i = m := by omega
    have turn := end_turn (p := p) (by omega) (fun j hj => pos j (by omega)) dec
    simp only [last,Prod.snd_neg,Prod.fst_neg,mul_neg,neg_mul]
    omega
  · intro i hi
    by_cases ht : i < m
    · rw [shift i (mem_range.mpr ht)]
      exact len_pos (pos _ (by omega))
    rw [show f i = -edge p 0 from if_neg ht,neg]
    exact len_pos h0
  · rw [sum_range_succ, sum_range_succ' (fun i => length₁ (edge p i)),last,neg]
    exact congrArg (· + length₁ (edge p 0)) (sum_congr rfl (fun i hi => by rw [shift i hi]))
  · rw [sum_range_succ,last]
    have diff : (∑ i ∈ range m, chord (edge p i) (f i)) ≤
        ∑ i ∈ range m, (level (edge p i) - level (edge p (i + 1))) := by
      refine sum_le_sum (fun i hi => ?_)
      have ht := mem_range.mp hi
      rw [shift i hi]
      exact chord_step (pos i (by omega)) (pos _ (by omega)) (dec i ht)
    rw [sum_range_sub' (fun i => level (edge p i))] at diff
    linarith [chord_end (pos m (by omega)) h0]

end HellyNumbers.Overlap
