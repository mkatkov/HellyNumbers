import HellyNumbers.Rigidity

/-! # Nonvertices in the lattice of two simultaneous fits

An integer linear functional bounded on all other points is bounded at
a point in their symmetric convex hull. This dual formulation avoids
choosing barycentric coordinates. -/

namespace HellyNumbers.Overlap
open Finset

variable {N h i j k : ℕ} {U S : Finset ℕ} {x y z : ℕ → ℤ}

/-- A common unit multiplier in the first column lets us subtract
integer multiples of that column from each subsequent column. -/
theorem proportional_mod (a : Represents N S x) (b : Represents N S y) :
    ∃ c : ℤ, ∀ i ∈ S, (N : ℤ) ∣ y i - c * x i := by
  obtain ⟨_, ⟨u,rfl⟩, hx⟩ := a
  obtain ⟨v,_,hy⟩ := b
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective (v * (↑(u⁻¹) : ZMod N))
  refine ⟨c, fun i hi => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    hc, hy i hi, hx i hi, mul_assoc, ← mul_assoc (↑(u⁻¹) : ZMod N)]
  simp

def minor (x y z : ℕ → ℤ) (i j k : ℕ) : ℤ :=
  x i * y j * z k - x i * y k * z j +
  x j * y k * z i - x j * y i * z k +
  x k * y i * z j - x k * y j * z i

theorem minor_dvd (a : Represents N S x) (b : Represents N S y)
    (c : Represents N S z) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    (N : ℤ)^2 ∣ minor x y z i j k := by
  obtain ⟨d,hd⟩ := proportional_mod a b
  obtain ⟨e,he⟩ := proportional_mod a c
  let r := fun l => y l - d * x l
  let s := fun l => z l - e * x l
  have term (l m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) : (N : ℤ)^2 ∣ x l * r m * s n := by
    rw [sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (hd m hm) _) (he n hn)
  rw [show minor x y z i j k = minor x r s i j k by unfold minor r s; ring]
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub (term i j k hj hk)
    (term i k j hk hj)) (term j k i hk hi)) (term j i k hi hk))
    (term k i j hi hj)) (term k j i hj hi)

theorem minor_zero (a : Represents N S x) (b : Represents N S y)
    (c : Represents N S z) (sx : Small h S x) (sy : Small h S y) (sz : Small h S z)
    (big : 6 * h ^ 3 < N ^ 2) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    minor x y z i j k = 0 := by
  have term (l m n : ℕ) (hl : l ∈ S) (hm : m ∈ S) (hn : n ∈ S) :
      |x l * y m * z n| ≤ (h : ℤ)^3 := by
    rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_mul, pow_succ, sq]
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (sx l hl) (sy m hm)) (sz n hn)
  apply Int.eq_zero_of_abs_lt_dvd (minor_dvd a b c hi hj hk)
  have gt : 6 * (h : ℤ)^3 < (N : ℤ)^2 := by exact_mod_cast big
  unfold minor
  have t1 := abs_le.mp (term i j k hi hj hk)
  have t2 := abs_le.mp (term i k j hi hk hj)
  have t3 := abs_le.mp (term j k i hj hk hi)
  have t4 := abs_le.mp (term j i k hj hi hk)
  have t5 := abs_le.mp (term k i j hk hi hj)
  have t6 := abs_le.mp (term k j i hk hj hi)
  exact abs_lt.mpr (by omega)

/-- Integer span of the points indexed by S. -/
def lattice (x y : ℕ → ℤ) (S : Finset ℕ) : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ ((fun i => (x i, y i)) '' (S : Set ℕ))

/-- Dual test for being contained in the symmetric hull of S. -/
def Enclosed (x y : ℕ → ℤ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a b H : ℤ, (∀ i ∈ S, |a * x i + b * y i| ≤ H) → |a * x k + b * y k| ≤ H

private theorem lift_span {A B D : ℤ} {u v : ZMod N}
    (hx : ∀ i ∈ S, (x i : ZMod N) = u * i)
    (hz : ∀ i ∈ S, (z i : ZMod N) = v * i)
    (eq : ∀ i ∈ S, A * x i + B * y i = D * z i)
    {p : ℤ × ℤ} (hp : p ∈ lattice x y S) :
    ∃ t : ℤ, A * p.1 + B * p.2 = D * t ∧ u * (t : ZMod N) = v * p.1 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    refine ⟨z i,eq i hi,?_⟩
    dsimp
    rw [hx i hi,hz i hi]
    ring
  | zero => exact ⟨0,by simp,by simp⟩
  | add p q _ _ ih jh =>
    obtain ⟨t,ht,et⟩ := ih
    obtain ⟨s,hs,es⟩ := jh
    exact ⟨t+s,by simp only [Prod.fst_add,Prod.snd_add]; linear_combination ht + hs,
      by simp [mul_add,et,es]⟩
  | smul r p _ ih =>
    obtain ⟨t,ht,et⟩ := ih
    refine ⟨r*t,?_,?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination r * ht
    · simp only [Prod.smul_fst, smul_eq_mul, Int.cast_mul]
      rw [mul_left_comm u,et,mul_left_comm]

/-- Deleting k leaves all points needed to bound the third fit on k.
In particular the argument works when only two independent points remain. -/
theorem nonvertex (c : Critical N h U) (hk : k ∈ U) (sub : S ⊆ U.erase k)
    (a : Represents N (insert k S) x) (b : Represents N S y)
    (sx : Small h S x) (sy : Small h S y) (big : 6 * h ^ 3 < N ^ 2)
    (hi : i ∈ S) (hj : j ∈ S) (indep : x i * y j ≠ x j * y i)
    (inside : Enclosed x y S k) :
    (x k, y k) ∉ lattice x y S := by
  intro mem
  obtain ⟨z, rz, sz⟩ := c.drop k hk
  let A := y j * z i - y i * z j
  let B := x i * z j - x j * z i
  let D := x i * y j - x j * y i
  have dn : D ≠ 0 := sub_ne_zero.mpr indep
  have eq (l : ℕ) (hl : l ∈ S) : A * x l + B * y l = D * z l := by
    have zero := minor_zero (a.restrict (subset_insert _ _)) b (rz.restrict sub)
      sx sy (fun m hm => sz m (sub hm)) big hi hj hl
    unfold minor at zero
    unfold A B D
    linear_combination -zero
  obtain ⟨u,hu,hx⟩ := a
  obtain ⟨v,hv,hz⟩ := rz
  obtain ⟨t, ht, et⟩ := lift_span (fun l hl => hx l (mem_insert_of_mem hl))
    (fun l hl => hz l (sub hl)) eq mem
  change A * x k + B * y k = D * t at ht
  change u * (t : ZMod N) = v * x k at et
  have htk : (t : ZMod N) = v * k := hu.mul_left_cancel (by
    rw [et, hx k (mem_insert_self ..)]
    ring)
  have small : t.natAbs ≤ h := by
    have le := inside A B (|D| * h) (by
      intro l hl
      rw [eq l hl, abs_mul, Int.abs_eq_natAbs (z l)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast sz l (sub hl)) (abs_nonneg _))
    rw [ht, abs_mul] at le
    have bound := le_of_mul_le_mul_left le (abs_pos.mpr dn)
    rw [Int.abs_eq_natAbs] at bound
    exact_mod_cast bound
  apply c.bad
  refine ⟨fun m => if m = k then t else z m,⟨v,hv,?_⟩,?_⟩
  · intro m hm
    by_cases e : m = k
    · simpa [e] using htk
    simpa [e] using hz m (mem_erase.mpr ⟨e,hm⟩)
  intro m hm
  by_cases e : m = k
  · simpa [e] using small
  simpa [e] using sz m (mem_erase.mpr ⟨e,hm⟩)

/-- Membership in the symmetric real hull implies the dual bound. -/
theorem enclosed_of_hull
    (inside : ((x k : ℝ), (y k : ℝ)) ∈ convexHull ℝ
      {p : ℝ × ℝ | ∃ i ∈ S, p = ((x i : ℝ), (y i : ℝ)) ∨ p = -((x i : ℝ), (y i : ℝ))}) :
    Enclosed x y S k := by
  intro a b H hS
  let f : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (a : ℝ) • LinearMap.fst ℝ ℝ ℝ + (b : ℝ) • LinearMap.snd ℝ ℝ ℝ
  have cv := (convex_Icc (𝕜 := ℝ) (-(H : ℝ)) (H : ℝ)).linear_preimage f
  have point (i) (hi : i ∈ S) : |f ((x i : ℝ), (y i : ℝ))| ≤ (H : ℝ) := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    exact_mod_cast hS i hi
  have res : |f ((x k : ℝ), (y k : ℝ))| ≤ (H : ℝ) := by
    apply abs_le.mpr
    refine convexHull_min ?_ cv inside
    rintro p ⟨i,hi,rfl|rfl⟩
    · exact abs_le.mp (point i hi)
    exact abs_le.mp (by rw [map_neg,abs_neg]; exact point i hi)
  simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul] at res
  exact_mod_cast res

/-- Index in the ambient integral plane. -/
noncomputable def covol (x y : ℕ → ℤ) (S : Finset ℕ) :=
  (lattice x y S).toAddSubgroup.index

theorem lattice_mono {V : Finset ℕ} (sub : V ⊆ S) : lattice x y V ≤ lattice x y S :=
  Submodule.span_mono (Set.image_mono (show (V : Set ℕ) ⊆ S from fun _ hi => sub hi))

theorem point_mem (x y : ℕ → ℤ) (hi : i ∈ S) : (x i,y i) ∈ lattice x y S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem modulus_dvd (a : Represents N S x) (b : Represents N S y) :
    N ∣ covol x y S := by
  obtain ⟨d,hd⟩ := proportional_mod a b
  let f : ℤ × ℤ →+ ZMod N :=
    { toFun := fun p => ↑(p.2 - d * p.1)
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective v
    exact ⟨(0,t),by simpa [f] using ht⟩
  have ind : f.ker.index = N := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv,Nat.card_zmod]
  have sub : lattice x y S ≤ f.ker.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro p ⟨i,hi,rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (hd i hi)
  rw [← ind]
  exact AddSubgroup.index_dvd_of_le (K := f.ker) (H := (lattice x y S).toAddSubgroup) sub

/-- A parallelogram in a lattice has integral area in lattice units. -/
theorem covol_dvd_det {p q : ℤ × ℤ} (hp : p ∈ lattice x y S) (hq : q ∈ lattice x y S) :
    covol x y S ∣ (p.1*q.2 - q.1*p.2).natAbs := by
  by_cases e : p.1*q.2 - q.1*p.2 = 0
  · simp [e]
  let f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := fun z => z.1 • p + z.2 • q
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }
  have inj : Function.Injective f := by
    intro r s eq
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    simp [f] at ex ey
    apply Prod.ext
    · apply mul_left_cancel₀ e
      linear_combination q.2 * ex - q.1 * ey
    · apply mul_left_cancel₀ e
      linear_combination p.1 * ey - p.2 * ex
  have sub : f.range ≤ lattice x y S := by
    rintro _ ⟨r,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ r.1 hp) (Submodule.smul_mem _ r.2 hq)
  have ind : (LinearMap.det f).natAbs = f.range.toAddSubgroup.index :=
    Submodule.natAbs_det_equiv f.range (LinearEquiv.ofInjective f inj)
  have det : LinearMap.det f = p.1*q.2 - q.1*p.2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, f]
  rw [← det, ind]
  exact AddSubgroup.index_dvd_of_le (K := (lattice x y S).toAddSubgroup) sub

variable {V T : Finset ℕ}

theorem index_growth (pos : 0 < covol x y V)
    (irred : ∀ k ∈ T, (x k, y k) ∉ lattice x y ((V ∪ T).erase k))
    (dis : Disjoint V T) :
    2 ^ T.card * covol x y (V ∪ T) ≤ covol x y V := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T out ih =>
    have vk : k ∉ V := fun hk => Finset.disjoint_left.mp dis hk (mem_insert_self ..)
    have st : V ∪ T ⊆ V ∪ insert k T := union_subset_union (Subset.refl _) (subset_insert ..)
    have prev := ih (fun i hi mem => irred i (mem_insert_of_mem hi)
      (lattice_mono (erase_subset_erase _ st) mem))
      (Disjoint.mono_right (subset_insert ..) dis)
    have earlier : 0 < covol x y (V ∪ T) := Nat.pos_of_dvd_of_pos
      (AddSubgroup.index_dvd_of_le (H := (lattice x y V).toAddSubgroup)
        (K := (lattice x y (V ∪ T)).toAddSubgroup) (lattice_mono subset_union_left)) pos
    let L := (lattice x y (V ∪ T)).toAddSubgroup
    let M := (lattice x y (V ∪ insert k T)).toAddSubgroup
    have scale : L.relIndex M * covol x y (V ∪ insert k T) = covol x y (V ∪ T) :=
      AddSubgroup.relIndex_mul_index (show L ≤ M from lattice_mono st)
    have nz : L.relIndex M ≠ 0 := by
      intro e
      rw [e,zero_mul] at scale
      omega
    have ne : L.relIndex M ≠ 1 := by
      intro e
      have incl : lattice x y (V ∪ insert k T) ≤ lattice x y (V ∪ T) :=
        AddSubgroup.relIndex_eq_one.mp e
      apply irred k (mem_insert_self ..)
      apply lattice_mono _ (incl (point_mem x y (mem_union_right _ (mem_insert_self ..))))
      exact fun i hi => mem_erase.mpr ⟨by rintro rfl; simp [vk,out] at hi,st hi⟩
    rw [card_insert_of_notMem out,pow_succ,mul_assoc]
    apply le_trans _ prev
    exact Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ (show 2 ≤ L.relIndex M by omega)).trans_eq scale)

/-- If a retained set V contains two independent points and encloses all
remaining points on the overlap, its lattice has index at least 2^t N. -/
theorem vertex_index (c : Critical N h U) (sub : S ⊆ U)
    (a : Represents N S x) (b : Represents N S y)
    (sx : Small h S x) (sy : Small h S y) (big : 6 * h ^ 3 < N ^ 2)
    (vs : V ⊆ S) (hi : i ∈ V) (hj : j ∈ V) (indep : x i * y j ≠ x j * y i)
    (inside : ∀ k ∈ S \ V, Enclosed x y V k) :
    2 ^ (S \ V).card * N ≤ covol x y V := by
  have pos {W : Finset ℕ} (hw : V ⊆ W) : 0 < covol x y W :=
    Nat.pos_of_dvd_of_pos (covol_dvd_det (point_mem x y (hw hi)) (point_mem x y (hw hj)))
      (Int.natAbs_pos.mpr (sub_ne_zero.mpr indep))
  have irr (k) (hk : k ∈ S \ V) : (x k,y k) ∉ lattice x y (S.erase k) := by
    obtain ⟨ks,kv⟩ := mem_sdiff.mp hk
    have ve : V ⊆ S.erase k :=
      fun l hl => mem_erase.mpr ⟨by rintro rfl; contradiction,vs hl⟩
    exact nonvertex c (sub ks) (erase_subset_erase k sub)
      (a.restrict (insert_subset ks (erase_subset ..))) (b.restrict (erase_subset ..))
      (fun l hl => sx l (mem_erase.mp hl).2) (fun l hl => sy l (mem_erase.mp hl).2)
      big (ve hi) (ve hj) indep
      (fun r s H bd => inside k hk r s H (fun l hl => bd l (ve hl)))
  have uni : V ∪ (S \ V) = S := union_sdiff_of_subset vs
  have bound := index_growth (pos (Subset.refl _)) (T := S \ V)
    (by rw [uni]; exact irr) disjoint_sdiff
  rw [uni] at bound
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos vs) (modulus_dvd a b))).trans bound

end HellyNumbers.Overlap
