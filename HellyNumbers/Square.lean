import Mathlib

/-! # Rigidity from three signed residue classes

A fitting multiplier gives small signed integer lifts on the
selected residues. As soon as three residues are distinct up to sign, all
such lifts are proportional over the rationals. -/

namespace HellyNumbers.Square

open Finset
variable {p a b u v w j k m : ℕ} [Fact p.Prime] {U : Finset ℕ}

/-- Distinct representatives up to sign, modulo p². -/
def Separated (p : ℕ) (U : Finset ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, (u : ZMod (p ^ 2)) = v ∨ (u : ZMod (p ^ 2)) = -v → u = v

/-- A signed lift of the exceptional product. -/
def shortLift (p a u : ℕ) := (((a * u : ℕ) : ZMod (p ^ 2))).valMinAbs

private theorem lift_unit (h : ¬ p ∣ a) : IsUnit (a : ZMod (p ^ 2)) :=
  (ZMod.isUnit_iff_coprime ..).mpr
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).pow_left 2).symm

private theorem lift_nz (bad : ¬ p ∣ a) (live : ¬ p ∣ u) :
    shortLift p a u ≠ 0 := by
  classical
  rw [shortLift, ne_eq, ZMod.valMinAbs_eq_zero, Nat.cast_mul]
  haveI : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)⟩
  exact ((lift_unit bad).mul (lift_unit (live))).ne_zero

private theorem lift_inj (sep : Separated p U) (hu : u ∈ U) (hv : v ∈ U)
    (ha : ¬ p ∣ a) (eq : |shortLift p a u| = |shortLift p a v|) : u = v := by
  unfold shortLift at eq
  rw [ZMod.abs_valMinAbs_eq_abs_valMinAbs, Nat.cast_mul, Nat.cast_mul, ← mul_neg] at eq
  exact sep u hu v hv (eq.imp (lift_unit ha).mul_left_cancel (lift_unit ha).mul_left_cancel)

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

omit [Fact p.Prime] in
private theorem wrap {x y z t : ℤ}
    (hx : |x| < p) (hy : |y| < p) (hz : |z| < p) (ht : |t| < p)
    (dv : (p : ℤ) ^ 2 ∣ x * t - y * z) (ne : x * t - y * z ≠ 0) :
    |x * t - y * z| = (p : ℤ) ^ 2 ∧ (x * y) * (z * t) < 0 := by
  have h := one_wrap (x := x * t) (y := y * z) (q := (p : ℤ) ^ 2)
    (by rw [abs_mul, sq]; gcongr) (by rw [abs_mul, sq]; gcongr) dv ne
  exact ⟨h.1, by rw [show x * y * (z * t) = x * t * (y * z) by ring]; exact h.2⟩

omit [Fact p.Prime] in
private theorem no_triangle {x y z t r s : ℤ}
    (hr : 0 < |r|)
    (xr : |x| ≠ |r|) (zr : |z| ≠ |r|)
    (pos : 0 < (p : ℤ) ^ 2)
    (a : |x * t - y * z| = (p : ℤ) ^ 2 ∧ (x * y) * (z * t) < 0)
    (b : x * s - y * r ≠ 0 → |x * s - y * r| = (p : ℤ) ^ 2 ∧ (x * y) * (r * s) < 0)
    (c : z * s - t * r ≠ 0 → |z * s - t * r| = (p : ℤ) ^ 2 ∧ (z * t) * (r * s) < 0) : False := by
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

def Fits (p : ℕ) (U : Finset ℕ) (a : ℕ) : Prop :=
  ¬ p ∣ a ∧ ∀ u ∈ U, |shortLift p a u| < (p : ℤ)

/-- Three different signed classes eliminate the possibility of two
nonproportional short representatives. -/
theorem sparse_proportional (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (many : 3 ≤ U.card) (fa : Fits p U a) (fb : Fits p U b)
    (hu : u ∈ U) (hv : v ∈ U) :
    shortLift p a u * shortLift p b v = shortLift p b u * shortLift p a v := by
  classical
  have det (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) := wrap
    (fa.2 i hi) (fb.2 i hi) (fa.2 j hj)
    (fb.2 j hj) (by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [shortLift, Int.cast_sub, Int.cast_mul, ZMod.coe_valMinAbs, Nat.cast_mul]
      ring)
  obtain ⟨w, hw, diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset ℕ).card < U.card from lt_of_le_of_lt card_le_two many)
  simp only [mem_insert,mem_singleton,not_or] at diff
  by_cases same : u = v
  · rw [same,mul_comm]
  have inj := fun i hi j hj => lift_inj sep (u:=i) (v:=j) hi hj fa.1
  by_contra bad
  exact no_triangle (p:=p) (abs_pos.mpr (lift_nz fa.1 (live hw)))
    (mt (inj _ hu _ hw) (Ne.symm diff.1)) (mt (inj _ hv _ hw) (Ne.symm diff.2))
    (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    (det u v hu hv (sub_ne_zero.mpr bad)) (det u w hu hw) (det v w hv hw)

/-- Common divisor of the signed products on a set of unit residues. -/
def scale (p : ℕ) (U : Finset ℕ) (a : ℕ) :=
  U.gcd fun u => (shortLift p a u).natAbs

/-- Largest coordinate of the primitive vector of signed products. -/
def height (p : ℕ) (U : Finset ℕ) (a : ℕ) :=
  U.sup fun u => (shortLift p a u).natAbs / scale p U a

private theorem scale_pos (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (fa : Fits p U a) (hu : u ∈ U) :
    0 < scale p U a :=
  Nat.pos_of_dvd_of_pos (gcd_dvd hu) (Int.natAbs_pos.mpr (lift_nz fa.1 (live hu)))

omit [Fact p.Prime] in
private theorem normalized (hu : u ∈ U) :
    (shortLift p a u).natAbs / scale p U a * scale p U a = (shortLift p a u).natAbs :=
  Nat.div_mul_cancel (gcd_dvd hu)

theorem card_le_height (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (fa : Fits p U a) : U.card ≤ height p U a := by
  rw [← show (Icc 1 (height p U a)).card = height p U a by rw [Nat.card_Icc]; omega]
  apply card_le_card_of_injOn (fun u => (shortLift p a u).natAbs / scale p U a)
  · intro u hu
    refine mem_Icc.mpr ⟨?_,le_sup (f := fun i => (shortLift p a i).natAbs / scale p U a) hu⟩
    have n := Int.natAbs_pos.mpr (lift_nz fa.1 (live hu))
    exact Nat.div_pos (Nat.le_of_dvd n (gcd_dvd hu)) (scale_pos live fa hu)
  intro u hu v hv eq
  have same := congrArg (· * scale p U a) eq
  dsimp only at same
  rw [normalized hu, normalized hv] at same
  exact lift_inj sep hu hv fa.1 (by rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs,same])

private theorem scale_eq (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (many : 3 ≤ U.card) (fa : Fits p U a) (fb : Fits p U b) (hu : u ∈ U) :
    (shortLift p a u).natAbs * scale p U b =
      (shortLift p b u).natAbs * scale p U a := by
  have e (v : ℕ) (hv : v ∈ U) :
      (shortLift p a u).natAbs * (shortLift p b v).natAbs =
        (shortLift p b u).natAbs * (shortLift p a v).natAbs := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul,sparse_proportional live sep many fa fb hu hv]
  have h := gcd_congr (show U = U from rfl) e
  simpa [Finset.gcd_mul_left,scale] using h

/-- Even when all first digits differ, the sample determines one
progression containing every possible failed coefficient up to sign. -/
theorem sparse_progression (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (many : 3 ≤ U.card) (fa : Fits p U a) (fb : Fits p U b) :
    0 < scale p U b ∧ height p U a * scale p U b < p ∧
      ((b : ZMod (p ^ 2)) * scale p U a = (a : ZMod (p ^ 2)) * scale p U b ∨
        (b : ZMod (p ^ 2)) * scale p U a = -((a : ZMod (p ^ 2)) * scale p U b)) := by
  obtain ⟨u,hu,maxi⟩ := exists_max_image U
    (fun i => (shortLift p a i).natAbs / scale p U a) (card_pos.mp (by omega))
  have eq := scale_eq live sep many fa fb hu
  refine ⟨scale_pos live fb hu, ?_, ?_⟩
  · have he : height p U a = (shortLift p a u).natAbs / scale p U a :=
      le_antisymm (Finset.sup_le maxi)
        (le_sup (f := fun i => (shortLift p a i).natAbs / scale p U a) hu)
    have h : height p U a * scale p U b = (shortLift p b u).natAbs := by
      apply mul_right_cancel₀ (scale_pos live fa hu).ne'
      rw [he,mul_right_comm,normalized hu,eq]
    have lt := fb.2 u hu
    rw [Int.abs_eq_natAbs] at lt
    rw [h]
    exact_mod_cast lt
  have e : |shortLift p b u * (scale p U a : ℤ)| = |shortLift p a u * (scale p U b : ℤ)| := by
    simp only [Int.abs_eq_natAbs,Int.natAbs_mul,Int.natAbs_natCast,eq]
  have unit := (lift_unit (live hu))
  rcases abs_eq_abs.mp e with e|e
  · left
    apply unit.mul_right_cancel
    have h := congrArg (fun i : ℤ => (i : ZMod (p ^ 2))) e
    simp only [Int.cast_mul, shortLift,ZMod.coe_valMinAbs,Nat.cast_mul,Int.cast_natCast] at h
    rw [mul_right_comm,mul_right_comm (a : ZMod (p ^ 2))]
    exact h
  right
  apply unit.mul_right_cancel
  have h := congrArg (fun i : ℤ => (i : ZMod (p ^ 2))) e
  simp only [Int.cast_mul,Int.cast_neg,shortLift,
    ZMod.coe_valMinAbs,Nat.cast_mul,Int.cast_natCast] at h
  rw [neg_mul,mul_right_comm,mul_right_comm (a : ZMod (p ^ 2))]
  exact h



private theorem abs_extends (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (many : 3 ≤ U.card) (fa : Fits p U a) (fb : Fits p U b) (hj : j ∈ U)
    (le : (shortLift p a k).natAbs ≤ (shortLift p a j).natAbs)
    (dv : scale p U a ∣ (shortLift p a k).natAbs) :
    |shortLift p b k| < (p : ℤ) := by
  have e (v : ℕ) (hv : v ∈ U) :
      (shortLift p a j).natAbs * (shortLift p b v).natAbs =
        (shortLift p b j).natAbs * (shortLift p a v).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, sparse_proportional live sep many fa fb hj hv]
  have eq : (shortLift p a j).natAbs * scale p U b =
      (shortLift p b j).natAbs * scale p U a := by
    simpa [Finset.gcd_mul_left, scale] using gcd_congr (show U = U from rfl) e
  have bound := sparse_progression live sep many fa fa
  have large := many.trans (card_le_height live sep fa)
  have unit : IsUnit (scale p U a : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide)).mpr
      (Nat.not_dvd_of_pos_of_lt bound.1
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) bound.2.1))
  have div : (scale p U a : ℤ) ∣ shortLift p a k := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact dv
  obtain ⟨q, hq⟩ := div
  have ratio := (sparse_progression live sep many fa fb).2.2
  have scale_eq : (k : ZMod (p ^ 2)) * a = q * (scale p U a : ZMod (p ^ 2)) := by
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) hq
    simp only [shortLift, ZMod.coe_valMinAbs, Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
    rw [mul_comm, h, mul_comm]
  let z : ℤ := q * scale p U b
  have mod : ((shortLift p b k : ℤ) : ZMod (p ^ 2)) = z ∨
      ((shortLift p b k : ℤ) : ZMod (p ^ 2)) = -(z : ZMod (p ^ 2)) := by
    simp only [shortLift, ZMod.coe_valMinAbs, Nat.cast_mul, z, Int.cast_mul, Int.cast_natCast]
    rcases ratio with r|r
    · left
      apply unit.mul_right_cancel
      rw [mul_comm _ (k : ZMod (p ^ 2)), mul_assoc, r, ← mul_assoc, scale_eq, mul_right_comm]
    right
    apply unit.mul_right_cancel
    rw [mul_comm _ (k : ZMod (p ^ 2)), mul_assoc, r, mul_neg, ← mul_assoc, scale_eq,
      neg_mul, mul_right_comm]
  have small : (shortLift p b k).natAbs ≤ z.natAbs := by
    rcases mod with h|h
    · exact ZMod.natAbs_min_of_le_div_two (p ^ 2) _ _ h (ZMod.natAbs_valMinAbs_le _)
    rw [← Int.cast_neg] at h
    exact (ZMod.natAbs_min_of_le_div_two (p ^ 2) _ _ h
      (ZMod.natAbs_valMinAbs_le _)).trans_eq (Int.natAbs_neg _)
  have lim : z.natAbs ≤ (shortLift p b j).natAbs := by
    apply Nat.le_of_mul_le_mul_right _ bound.1
    rw [← eq, show z = q * scale p U b from rfl, Int.natAbs_mul, Int.natAbs_natCast,
      mul_right_comm, mul_comm q.natAbs]
    apply Nat.mul_le_mul_right
    rwa [hq, Int.natAbs_mul, Int.natAbs_natCast] at le
  have lt := fb.2 j hj
  rw [Int.abs_eq_natAbs] at lt ⊢
  exact lt_of_le_of_lt (Int.ofNat_le.mpr (small.trans lim)) lt

private theorem divisor_injection (I : Finset ℕ) (f : ℕ → ℕ) (hj : j ∈ I) (nz : f j ≠ 0)
    (essential : ∀ k ∈ I.erase j, ¬ (I.erase k).gcd f ∣ f k) :
    2 ^ (I.erase j).card ≤ (f j).divisors.card := by
  rw [← card_powerset]
  let D := fun V : Finset ℕ => (insert j V).gcd f
  have sub {A B : Finset ℕ} (ha : A ∈ (I.erase j).powerset) (hb : B ∈ (I.erase j).powerset)
      (eq : D A = D B) : A ⊆ B := by
    intro i hi
    have mem := mem_powerset.mp ha hi
    by_contra no
    apply essential i mem
    have dv : (I.erase i).gcd f ∣ D B := by
      apply Finset.dvd_gcd
      intro t ht
      rcases mem_insert.mp ht with rfl|inB
      · exact Finset.gcd_dvd (mem_erase.mpr ⟨Ne.symm (mem_erase.mp mem).1, hj⟩)
      exact Finset.gcd_dvd (mem_erase.mpr
        ⟨fun h => no (h ▸ inB), (mem_erase.mp (mem_powerset.mp hb inB)).2⟩)
    rw [← eq] at dv
    exact dv.trans (Finset.gcd_dvd (mem_insert_of_mem hi))
  exact card_le_card_of_injOn D
    (fun _ _ => Nat.mem_divisors.mpr ⟨Finset.gcd_dvd (mem_insert_self ..), nz⟩)
    (fun _ ha _ hb eq => Subset.antisymm (sub ha hb eq) (sub hb ha eq.symm))

/-- If a minimal certificate needs five or more residues, then some positive
integer below p has at least 2^(m−2) divisors for m the certificate size. -/
theorem minimal_divisors (live : ∀ ⦃i⦄, i ∈ U → ¬ p ∣ i) (sep : Separated p U)
    (many : 5 ≤ U.card) (none : ∀ a, ¬ Fits p U a)
    (drop : ∀ i ∈ U, ∃ a, Fits p (U.erase i) a) :
    ∃ n, 0 < n ∧ n < p ∧ 2 ^ (U.card - 2) ≤ n.divisors.card := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨a, fa⟩ := drop i hi
  let I := U.erase i
  let f := fun k => (shortLift p a k).natAbs
  have size : I.card = U.card - 1 := card_erase_of_mem hi
  obtain ⟨j, hj, largest⟩ := exists_max_image I f (card_pos.mp (by omega))
  have sub : I ⊆ U := erase_subset ..
  have lt := fa.2 j hj
  rw [Int.abs_eq_natAbs] at lt
  have pos : 0 < f j := by
    apply Int.natAbs_pos.mpr
    rw [shortLift, ne_eq, ZMod.valMinAbs_eq_zero, ZMod.natCast_eq_zero_iff]
    exact fun h => (Fact.out : p.Prime).not_dvd_mul fa.1 (live (sub hj))
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
  refine ⟨f j, pos, by exact_mod_cast lt, ?_⟩
  rw [show U.card - 2 = (I.erase j).card by rw [card_erase_of_mem hj]; omega]
  apply divisor_injection I f hj pos.ne'
  intro k hk dv
  obtain ⟨ne, mem⟩ := mem_erase.mp hk
  obtain ⟨b, fb⟩ := drop k (sub mem)
  have sub' : I.erase k ⊆ U := (erase_subset ..).trans sub
  have both : I.erase k ⊆ U.erase k := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1, sub' ht⟩
  have a' : Fits p (I.erase k) a :=
    ⟨fa.1, fun t ht => fa.2 t (mem_erase.mp ht).2⟩
  have b' : Fits p (I.erase k) b :=
    ⟨fb.1, fun t ht => fb.2 t (both ht)⟩
  have good := abs_extends (fun _ h => live (sub' h))
    (fun x hx y hy => sep _ (sub' hx) _ (sub' hy))
    (by rw [card_erase_of_mem mem]; omega) a' b'
    (mem_erase.mpr ⟨ne.symm, hj⟩) (largest k mem) dv
  apply none b
  refine ⟨fb.1, fun t ht => ?_⟩
  by_cases eq : t = k
  · exact eq.symm ▸ good
  exact fb.2 t (mem_erase.mpr ⟨eq, ht⟩)

end HellyNumbers.Square
