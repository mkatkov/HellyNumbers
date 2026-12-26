import Mathlib

/-! # Signed interval translates in an arbitrary residue ring

Indices are natural representatives of units. A fit is a single unit
multiplier sending every index to a signed representative of height ≤ h.
-/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ} {x y : ℕ → ℤ}

def Represents (N : ℕ) (U : Finset ℕ) (x : ℕ → ℤ) : Prop :=
  ∃ a : ZMod N, IsUnit a ∧ ∀ i ∈ U, (x i : ZMod N) = a * i

def Small (h : ℕ) (U : Finset ℕ) (x : ℕ → ℤ) : Prop := ∀ i ∈ U, (x i).natAbs ≤ h

def Fits (N h : ℕ) (U : Finset ℕ) : Prop :=
  ∃ x, Represents N U x ∧ Small h U x

structure Critical (N h : ℕ) (U : Finset ℕ) : Prop where
  unit : ∀ i ∈ U, IsUnit (i : ZMod N)
  bad : ¬ Fits N h U
  drop : ∀ i ∈ U, Fits N h (U.erase i)

theorem Represents.restrict {V : Finset ℕ} (a : Represents N U x) (s : V ⊆ U) :
    Represents N V x := by
  obtain ⟨b,hb,t⟩ := a
  exact ⟨b,hb,fun i hi => t i (s hi)⟩

theorem Represents.unit (a : Represents N U x) (unit : ∀ i ∈ U, IsUnit (i : ZMod N))
    {i : ℕ} (hi : i ∈ U) : IsUnit (x i : ZMod N) := by
  obtain ⟨b,hb,t⟩ := a
  rw [t i hi]
  exact hb.mul (unit i hi)

theorem Critical.distinct {V : Finset ℕ} (c : Critical N h U) {i j : ℕ} (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) (a : Represents N V x) (iv : i ∈ V) (jv : j ∈ V) : |x i| ≠ |x j| := by
  obtain ⟨b,hb,t⟩ := a
  intro eq
  obtain ⟨y,⟨d,hd,m⟩,s⟩ := c.drop i hi
  have hj' := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  obtain ⟨z,hz,small⟩ : ∃ z : ℤ, (z : ZMod N) = d * i ∧ z.natAbs ≤ h := by
    rcases abs_eq_abs.mp eq with e|e
    · have same : (i : ZMod N) = j := hb.mul_left_cancel (by rw [← t i iv,← t j jv,e])
      exact ⟨y j,by rw [m j hj',same],s j hj'⟩
    · have same : (i : ZMod N) = -j := hb.mul_left_cancel (by
        rw [mul_neg,← t i iv,← t j jv,e,Int.cast_neg])
      exact ⟨-y j,by rw [Int.cast_neg,m j hj',same,mul_neg],by simpa using s j hj'⟩
  apply c.bad
  refine ⟨fun k => if k = i then z else y k,⟨d,hd,?_⟩,?_⟩
  · intro k hk
    by_cases e : k = i
    · simpa [e] using hz
    · simpa [e] using m k (mem_erase.mpr ⟨e,hk⟩)
  intro k hk
  by_cases e : k = i
  · simpa [e] using small
  simpa [e] using s k (mem_erase.mpr ⟨e,hk⟩)

private theorem one_wrap {x y q : ℤ} (hx : |x| < q) (hy : |y| < q)
    (dv : q ∣ x - y) (ne : x - y ≠ 0) :
    |x - y| = q ∧ x * y < 0 := by
  obtain ⟨l,r⟩ := abs_lt.mp hx
  obtain ⟨s,t⟩ := abs_lt.mp hy
  have le : q ≤ |x - y| := le_of_not_gt fun lt => ne (Int.eq_zero_of_abs_lt_dvd dv lt)
  have d : q ∣ |x - y|-q := dvd_sub ((dvd_abs _ _).mpr dv) dvd_rfl
  have tight : |x - y| < q + q := (abs_sub _ _).trans_lt (add_lt_add hx hy)
  have e := Int.eq_zero_of_abs_lt_dvd d (abs_lt.mpr (by omega))
  have sides := le_abs.mp le
  constructor
  · omega
  rcases lt_or_ge x 0 with h|h
  · exact mul_neg_of_neg_of_pos h (by omega)
  exact mul_neg_of_pos_of_neg (by omega) (by omega)


private theorem no_triangle {x y z t r s : ℤ}
    (hr : 0 < |r|)
    (xr : |x| ≠ |r|) (zr : |z| ≠ |r|)
    (pos : 0 < (N : ℤ))
    (a : |x * t - y * z| = (N : ℤ) ∧ (x * y) * (z * t) < 0)
    (b : x * s - y * r ≠ 0 → |x * s - y * r| = (N : ℤ) ∧ (x * y) * (r * s) < 0)
    (c : z * s - t * r ≠ 0 → |z * s - t * r| = (N : ℤ) ∧ (z * t) * (r * s) < 0) : False := by
  have pl : (x * t - y * z) * r = (x * s - y * r) * z - (z * s - t * r) * x := by ring
  have nz := mul_pos pos hr
  have eq := congrArg abs pl
  rw [abs_mul,a.1] at eq
  by_cases hb : x * s - y * r = 0
  · rw [hb,zero_mul,zero_sub,abs_neg,abs_mul] at eq
    have hc : z * s - t * r ≠ 0 := by intro h; rw [h,abs_zero,zero_mul] at eq; omega
    rw [(c hc).1] at eq
    exact xr (mul_left_cancel₀ pos.ne' eq.symm)
  by_cases hc : z * s - t * r = 0
  · rw [hc,zero_mul,sub_zero,abs_mul,(b hb).1] at eq
    exact zr (mul_left_cancel₀ pos.ne' eq.symm)
  have h := mul_pos_of_neg_of_neg (b hb).2 (c hc).2
  rw [show x * y * (r * s) * (z * t * (r * s)) = x * y * (z * t) * (r * s) ^ 2 by ring] at h
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg a.2.le (sq_nonneg _))


theorem rigid (big : h ^ 2 < N) (many : 3 ≤ U.card)
    (a : Represents N U x) (b : Represents N U y) (sx : Small h U x) (sy : Small h U y)
    (nz : ∀ i ∈ U, x i ≠ 0) (diff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → |x i| ≠ |x j|)
    {i j : ℕ} (hi : i ∈ U) (hj : j ∈ U) : x i * y j = y i * x j := by
  obtain ⟨a,_,ha⟩ := a
  obtain ⟨b,_,hb⟩ := b
  have size (i) (hi : i ∈ U) (j) (hj : j ∈ U) : |x i * y j| < (N : ℤ) := by
    rw [Int.abs_eq_natAbs,Int.natAbs_mul]
    exact_mod_cast (Nat.mul_le_mul (sx _ hi) (sy _ hj)).trans_lt (by simpa [sq] using big)
  have det (i) (hi : i ∈ U) (j) (hj : j ∈ U) (ne : x i * y j - y i * x j ≠ 0) :
      |x i * y j - y i * x j| = (N : ℤ) ∧ (x i * y i) * (x j * y j) < 0 := by
    have dv : (N : ℤ) ∣ x i * y j - y i * x j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
          ha i hi,hb j hj,hb i hi,ha j hj]
      ring
    obtain ⟨eq,lt⟩ := one_wrap (size i hi j hj) (by rw [mul_comm]; exact size j hj i hi) dv ne
    exact ⟨eq,by convert lt using 1; ring⟩
  by_cases e : i = j
  · rw [e,mul_comm]
  obtain ⟨k,hk,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset ℕ).card < U.card from lt_of_le_of_lt card_le_two many)
  simp only [mem_insert,mem_singleton,not_or] at out
  by_contra eq
  exact no_triangle (N := N) (abs_pos.mpr (nz k hk))
    (diff i hi k hk (Ne.symm out.1)) (diff j hj k hk (Ne.symm out.2))
    (by omega) (det i hi j hj (sub_ne_zero.mpr eq)) (det i hi k hk) (det j hj k hk)

end HellyNumbers
