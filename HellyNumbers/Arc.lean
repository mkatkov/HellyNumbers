import Mathlib

/-! # Local certificates for containment in a short cyclic interval

Writing the length as a span d, an interval has d+1 positions. Relative
to an anchor, each position that fits with it has a unique displacement
in [-d,d] whenever 2d < r. Two extreme displacements and the anchor
then suffice to certify failure. For r > 3d the extremes alone suffice.
-/

namespace HellyNumbers
open Finset

/-- The positions indexed by U have representatives in [t,t+d] for some t. -/
def ArcFit (r d : ℕ) (U : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ t : ℤ, ∀ i ∈ U, ∃ z : ℤ, 0 ≤ z ∧ z ≤ (d : ℤ) ∧ (r : ℤ) ∣ f i - t - z

variable {r d : ℕ} {U : Finset ℕ} {f : ℕ → ℤ}

/-- A short representative of a displacement is determined by its residue. -/
private theorem disp_unique {m a b : ℤ}
    (da : (r : ℤ) ∣ m - a) (db : (r : ℤ) ∣ m - b)
    (lo : -(r : ℤ) < a - b) (hi : a - b < (r : ℤ)) : a = b := by
  have dv := dvd_sub db da
  rw [show m - b - (m - a) = a - b by ring] at dv
  have e := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.mpr ⟨lo,hi⟩)
  omega

private theorem displacement (h : ArcFit r d U f) {a i : ℕ} (ha : a ∈ U) (hi : i ∈ U) :
    ∃ x : ℤ, -(d : ℤ) ≤ x ∧ x ≤ (d : ℤ) ∧ (r : ℤ) ∣ f i - f a - x := by
  obtain ⟨t,rep⟩ := h
  obtain ⟨u,lu,hu,au⟩ := rep a ha
  obtain ⟨v,lv,hv,iv⟩ := rep i hi
  refine ⟨v-u,by omega,by omega,?_⟩
  rw [show f i - f a - (v-u) = f i - t - v - (f a - t - u) by ring]
  exact dvd_sub iv au

theorem arc_local (order : 2 * d < r)
    (localFit : ∀ V ⊆ U, V.card ≤ (if r ≤ 3 * d then 3 else 2) → ArcFit r d V f) :
    ArcFit r d U f := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨0,by simp⟩
  have pairs (i) (hi : i ∈ U) (j) (hj : j ∈ U) : ArcFit r d {i,j} f :=
    localFit {i,j} (by simp [insert_subset_iff,hi,hj]) (card_le_two.trans (by split <;> decide))
  choose! x lo hi rep using fun i h =>
    displacement (pairs a ha i h) (a := a) (i := i) (by simp) (by simp)
  obtain ⟨i,iv,left⟩ := exists_min_image U x ⟨a,ha⟩
  obtain ⟨j,jv,right⟩ := exists_max_image U x ⟨a,ha⟩
  have span : x j - x i ≤ d := by
    have l := lo i iv
    have h := hi j jv
    have b := left j jv
    by_cases short : r ≤ 3 * d
    · have fit := localFit {a,i,j} (by simp [insert_subset_iff,ha,iv,jv])
        (by rw [if_pos short]; exact card_le_three)
      obtain ⟨t,z⟩ := fit
      obtain ⟨u,lu,hu,du⟩ := z a (by simp)
      obtain ⟨v,lv,hv,dv⟩ := z i (by simp)
      obtain ⟨w,lw,hw,dw⟩ := z j (by simp)
      have eq (k : ℕ) (hk : k ∈ U) (m : ℤ) (lm : 0 ≤ m) (hm : m ≤ d)
          (dm : (r : ℤ) ∣ f k - t - m) : x k = m-u := by
        have ll := lo k hk
        have hh := hi k hk
        have dm' := dvd_sub dm du
        rw [show f k - t - m - (f a - t - u) = f k - f a - (m-u) by ring] at dm'
        exact disp_unique (rep k hk) dm' (by omega) (by omega)
      rw [eq i iv v lv hv dv,eq j jv w lw hw dw]
      omega
    · obtain ⟨v,lv,hv,dv⟩ := displacement (pairs i iv j jv) (a := i) (i := j)
        (by simp) (by simp)
      have dx := dvd_sub (rep j jv) (rep i iv)
      rw [show f j - f a - x j - (f i - f a - x i) = f j - f i - (x j - x i) by ring] at dx
      have e := disp_unique dx dv (by omega) (by omega)
      omega
  refine ⟨f a + x i, fun k hk => ⟨x k - x i,sub_nonneg.mpr (left k hk),?_,?_⟩⟩
  · have := right k hk
    omega
  rw [show f k - (f a + x i) - (x k - x i) = f k - f a - x k by ring]
  exact rep k hk

private theorem forward_pair {a b : ℕ} (h : f b = f a + d) :
    ArcFit r d {a,b} f := by
  refine ⟨f a, ?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨0,le_rfl,by omega,by simp⟩
  exact ⟨d,by omega,le_rfl,by simp [h]⟩

/-- At short orders, three successive multiples of d give a failing triple
whose pairs all fit. -/
theorem arc_three (order : 2 * d < r) (short : r ≤ 3 * d) {a b c : ℕ}
    (ha : f a = 0) (hb : f b = d) (hc : f c = 2 * (d : ℤ)) :
    ¬ ArcFit r d {a,b,c} f ∧ ArcFit r d {a,b} f ∧
      ArcFit r d {b,c} f ∧ ArcFit r d {a,c} f := by
  refine ⟨?_,forward_pair (by omega),forward_pair (by omega),?_⟩
  · rintro ⟨t,rep⟩
    obtain ⟨u,lu,hu,du⟩ := rep a (by simp)
    obtain ⟨v,lv,hv,dv⟩ := rep b (by simp)
    obtain ⟨w,lw,hw,dw⟩ := rep c (by simp)
    rw [ha] at du
    rw [hb] at dv
    rw [hc] at dw
    have e := Int.eq_zero_of_abs_lt_dvd (dvd_sub dv du) (abs_lt.mpr (by omega))
    have g := Int.eq_zero_of_abs_lt_dvd (dvd_sub dw dv) (abs_lt.mpr (by omega))
    omega
  refine ⟨2 * (d : ℤ), ?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · refine ⟨(r : ℤ) - 2 * d, by omega, by omega, ?_⟩
    rw [ha, show (0 : ℤ) - 2 * d - (r - 2 * d) = -(r : ℤ) by ring]
    exact dvd_neg.mpr dvd_rfl
  exact ⟨0,le_rfl,by omega,by simp [hc]⟩

/-- At long orders, two positions d+1 apart cannot fit. -/
theorem arc_two (pos : 0 < d) (long : 3 * d < r) {a b : ℕ}
    (ha : f a = 0) (hb : f b = (d : ℤ) + 1) : ¬ ArcFit r d {a,b} f := by
  intro h
  obtain ⟨x,l,u,dv⟩ := displacement h (a := a) (i := b) (by simp) (by simp)
  rw [ha,hb] at dv
  have e := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.mpr (by omega))
  omega

end HellyNumbers
