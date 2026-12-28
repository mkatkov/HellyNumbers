import HellyNumbers.Overlap

/-! # Constructing the upper boundary with integer separating functionals -/

namespace HellyNumbers.Overlap
open Finset
variable {x y : ℕ → ℤ} {V S : Finset ℕ} {h i j : ℕ}

def Exposed (x y : ℕ → ℤ) (V : Finset ℕ) (i : ℕ) : Prop :=
  ∃ a b : ℤ, ∀ j ∈ V, j ≠ i → |a * x j + b * y j| < |a * x i + b * y i|

theorem select_vertices (hi : i ∈ S) (hj : j ∈ S) (ind : x i * y j ≠ x j * y i)
    (nz : ∀ k ∈ S, x k ≠ 0) :
    ∃ V ⊆ S, 2 ≤ V.card ∧ (∀ k ∈ S, Enclosed x y V k) ∧
      ∀ k ∈ V, Exposed x y V k := by
  classical
  let F := S.powerset.filter (fun W => ∀ k ∈ S, Enclosed x y W k)
  have ss : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun k hk _ _ _ H => H k hk⟩
  obtain ⟨V,hv,minimal⟩ := exists_min_image F Finset.card ⟨S,ss⟩
  obtain ⟨vs,enc⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp vs
  have ne : V.Nonempty := by
    by_contra! e
    have z := enc i hi 1 0 0 (by simp [e])
    exact nz i hi (by simpa using z)
  obtain ⟨l,hl⟩ := ne
  have many : 2 ≤ V.card := by
    by_contra! small
    have eq (k) (hk : k ∈ V) : k = l :=
      (card_le_one.mp (by omega : V.card ≤ 1)) k hk l hl
    have vanish (k) (hk : k ∈ S) : y l * x k + (-x l) * y k = 0 := by
      have z := enc k hk (y l) (-x l) 0 (by
        intro t ht
        rw [eq t ht,show y l * x l + -x l * y l = 0 by ring]; simp)
      simpa using z
    apply ind
    apply mul_left_cancel₀ (nz l (sub hl))
    linear_combination x j * vanish i hi - x i * vanish j hj
  refine ⟨V,sub,many,enc,fun k hk => ?_⟩
  have out : ¬ Enclosed x y (V.erase k) k := by
    intro e
    apply (card_erase_lt_of_mem hk).not_ge
    apply minimal
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),?_⟩
    intro t ht a b H bd
    apply enc t ht a b H
    intro l hl
    by_cases same : l = k
    · exact same.symm ▸ e a b H bd
    exact bd l (mem_erase.mpr ⟨same,hl⟩)
  unfold Enclosed at out
  push Not at out
  obtain ⟨a,b,H,bd,lt⟩ := out
  exact ⟨a,b,fun l hl ne => (bd l (mem_erase.mpr ⟨ne,hl⟩)).trans_lt lt⟩

theorem exposed_independent (nz : ∀ k ∈ V, x k ≠ 0) (exp : ∀ k ∈ V, Exposed x y V k)
    (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    x i * y j ≠ x j * y i := by
  intro eq
  have smaller (k l) (hk : k ∈ V) (hl : l ∈ V) (diff : k ≠ l)
      (rel : x k * y l = x l * y k) (nz : x l ≠ 0) : |x l| < |x k| := by
    obtain ⟨a,b,H⟩ := exp k hk
    have lt := H l hl diff.symm
    have e : x k * (a * x l + b * y l) = x l * (a * x k + b * y k) := by
      linear_combination b * rel
    have e' := congrArg abs e
    rw [abs_mul,abs_mul] at e'
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left lt (abs_pos.mpr nz),
      mul_le_mul_of_nonneg_right bad (abs_nonneg (a * x l + b * y l))]
  exact (smaller i j hi hj ne eq (nz j hj)).asymm
    (smaller j i hj hi ne.symm eq.symm (nz i hi))

def UpperPoint (x y : ℕ → ℤ) (V : Finset ℕ) (i : ℕ) (p : ℤ × ℤ) : Prop :=
  (p = (x i,y i) ∨ p = -(x i,y i)) ∧
  ∃ a b : ℤ, 0 ≤ b ∧ ∀ j ∈ V, j ≠ i → |a * x j + b * y j| < a * p.1 + b * p.2

private theorem orient (exp : Exposed x y V i) :
    ∃ p, UpperPoint x y V i p := by
  obtain ⟨a,b,H⟩ := exp
  have aux : ∃ a b : ℤ, 0 ≤ b ∧ ∀ j ∈ V, j ≠ i →
      |a * x j + b * y j| < |a * x i + b * y i| := by
    by_cases pos : 0 ≤ b
    · exact ⟨a,b,pos,H⟩
    refine ⟨-a,-b,by omega,fun j hj ne => ?_⟩
    simpa only [neg_mul,← neg_add,abs_neg] using H j hj ne
  obtain ⟨a,b,hb,lt⟩ := aux
  rcases le_total 0 (a * x i + b * y i) with val|val
  · exact ⟨_,Or.inl rfl,a,b,hb,fun j hj ne => (lt j hj ne).trans_eq (abs_of_nonneg val)⟩
  refine ⟨_,Or.inr rfl,a,b,hb,fun j hj ne => ?_⟩
  simpa only [Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add] using
    (lt j hj ne).trans_eq (abs_of_nonpos val)

private theorem sorted_points {f : ℕ → ℤ} (inj : Set.InjOn f ↑V)
    (hm : j ∈ V) (top : ∀ i ∈ V, f i ≤ f j) :
    ∃ t : ℕ → ℕ, t 0 = j ∧ t V.card = j ∧ (∀ i ≤ V.card, t i ∈ V) ∧
      ∀ i k, 0 < i → i < k → k ≤ V.card → f (t i) < f (t k) := by
  let W := V.image f
  have sz : W.card = V.card := card_image_of_injOn inj
  let g := W.orderEmbOfFin sz
  have ex (i : Fin V.card) : ∃ k ∈ V, f k = g i :=
    mem_image.mp (W.orderEmbOfFin_mem sz i)
  choose k mem eq using ex
  let t := fun i : ℕ => if hi : 0 < i ∧ i ≤ V.card then k ⟨i - 1,by omega⟩ else j
  have pos := card_pos.mpr (show V.Nonempty from ⟨j,hm⟩)
  have last : t V.card = j := by
    have memj : f j ∈ Set.range g := by
      rw [show Set.range g = ↑W from W.range_orderEmbOfFin sz]
      exact mem_image_of_mem f hm
    obtain ⟨l,hl⟩ := memj
    unfold t
    rw [dif_pos ⟨pos,le_rfl⟩]
    apply inj (mem _) hm
    refine (top _ (mem _)).antisymm ?_
    rw [eq,← hl]
    exact g.monotone (Fin.le_def.mpr (by simp; omega))
  refine ⟨t,by simp [t],last,?_,?_⟩
  · intro i hi
    unfold t
    split
    · exact mem _
    · exact hm
  intro i l hi il hl
  unfold t
  rw [dif_pos ⟨hi,by omega⟩,dif_pos ⟨by omega,hl⟩,eq,eq]
  exact g.strictMono (Fin.lt_def.mpr (by simp; omega))

private theorem right_turn {p q r : ℤ × ℤ} {a b : ℤ}
    (ab : p.1 < q.1) (bc : q.1 < r.1) (hb : 0 ≤ b)
    (left : a * p.1 + b * p.2 < a * q.1 + b * q.2)
    (right : a * r.1 + b * r.2 < a * q.1 + b * q.2) :
    (q.1 - p.1) * (r.2 - q.2) < (r.1 - q.1) * (q.2 - p.2) := by
  apply lt_of_mul_lt_mul_left _ hb
  linear_combination (r.1 - q.1) * left + (q.1 - p.1) * right

theorem upper_chain (many : 2 ≤ V.card) (exp : ∀ k ∈ V, Exposed x y V k)
    (distinct : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → |x i| ≠ |x j|)
    (sx : Small h V x) (sy : Small h V y) :
    ∃ p : ℕ → ℤ × ℤ, (∀ i ≤ V.card, p i ∈ lattice x y V) ∧
      (∀ i ≤ V.card, |(p i).1| ≤ (h : ℤ) ∧ |(p i).2| ≤ (h : ℤ)) ∧
      p V.card = -p 0 ∧ (∀ i < V.card, (p i).1 < (p (i+1)).1) ∧
      ∀ i < V.card - 1, ((p (i+1)).1 - (p i).1) * ((p (i+2)).2 - (p (i+1)).2) <
        ((p (i+2)).1 - (p (i+1)).1) * ((p (i+1)).2 - (p i).2) := by
  obtain ⟨m,hm,top⟩ := exists_max_image V (fun i => |x i|) (card_pos.mp (by omega))
  have mx (k) (hk : k ∈ V) (ne : k ≠ m) : |x k| < |x m| :=
    lt_of_le_of_ne (top k hk) (distinct k hk m hm ne)
  have pick (i) (hi : i ∈ V) : ∃ q, UpperPoint x y V i q ∧ (i = m → q.1 = |x m|) := by
    by_cases e : i = m
    · subst i
      rcases le_total 0 (x m) with pos|neg
      · refine ⟨(x m,y m),⟨Or.inl rfl,1,0,by decide,fun k hk ne => ?_⟩,
          fun _ => (abs_of_nonneg pos).symm⟩
        simpa [abs_of_nonneg pos] using mx k hk ne
      · refine ⟨-(x m,y m),⟨Or.inr rfl,1,0,by decide,fun k hk ne => ?_⟩,
          fun _ => (abs_of_nonpos neg).symm⟩
        simpa [abs_of_nonpos neg] using mx k hk ne
    obtain ⟨q,hq⟩ := orient (exp i hi)
    exact ⟨q,hq,fun e' => (e e').elim⟩
  choose! q up endpt using pick
  let f := fun i => (q i).1
  have ab (i) (hi : i ∈ V) : |f i| = |x i| := by
    rcases (up i hi).1 with e|e <;> simp [f,e]
  have inj : Set.InjOn f ↑V := by
    intro i hi j hj eq
    by_contra ne
    exact distinct i hi j hj ne (by rw [← ab i hi,← ab j hj,eq])
  have fm : f m = |x m| := endpt m hm rfl
  obtain ⟨t,t0,tn,mem,lt⟩ := sorted_points inj hm (fun i hi =>
    (le_abs_self _).trans ((ab i hi).le.trans ((top i hi).trans fm.ge)))
  let p := fun i : ℕ => if i = 0 then -q m else q (t i)
  have sign (i) (hi : i ≤ V.card) :
      p i = (x (t i),y (t i)) ∨ p i = -(x (t i),y (t i)) := by
    by_cases z : i = 0
    · subst i
      rcases (up m hm).1 with e|e <;> simp [p,t0,e]
    simpa [p,z] using (up (t i) (mem i hi)).1
  have prev (i l) (il : i < l) (hl : l ≤ V.card) (inl : i ≠ 0 ∨ l < V.card) :
      t i ≠ t l := by
    by_cases z : i = 0
    · subst i
      have e := lt l V.card il (by omega) le_rfl
      rw [tn] at e
      rw [t0]
      exact fun eq => e.ne (congrArg f eq.symm)
    exact fun eq => (lt i l (by omega) il hl).ne (congrArg f eq)
  refine ⟨p,?_,?_,by simp [p,tn,show V.card ≠ 0 by omega],?_,?_⟩
  · intro i hi
    rcases sign i hi with e|e
    · rw [e]; exact point_mem x y (mem i hi)
    · rw [e]; exact Submodule.neg_mem _ (point_mem x y (mem i hi))
  · intro i hi
    have a := sx _ (mem i hi)
    have b := sy _ (mem i hi)
    rcases sign i hi with e|e <;> simp only [e,Prod.fst_neg,Prod.snd_neg,abs_neg,
      Int.abs_eq_natAbs] <;> omega
  · intro i hi
    by_cases z : i = 0
    · subst i
      have ne := prev 0 1 (by decide) (by omega) (Or.inr many)
      rw [t0] at ne
      have d := mx (t 1) (mem 1 (by omega)) ne.symm
      rw [← ab _ (mem 1 (by omega)),← fm] at d
      simpa [p,f] using (abs_lt.mp d).1
    simpa [p,z,f] using lt i (i+1) (by omega) (by omega) hi
  intro i hi
  obtain ⟨a,b,hb,sep⟩ := (up _ (mem (i+1) (by omega))).2
  have bd (k) (hk : k ≤ V.card) (ne : t k ≠ t (i+1)) :
      a * (p k).1 + b * (p k).2 < a * (p (i+1)).1 + b * (p (i+1)).2 := by
    have val := sep _ (mem k hk) ne
    rw [show p (i+1) = q (t (i+1)) by simp [p]]
    rcases sign k hk with e|e
    · rw [e]; exact (le_abs_self _).trans_lt val
    · rw [e,Prod.fst_neg,Prod.snd_neg,mul_neg,mul_neg,← neg_add]
      exact (neg_le_abs _).trans_lt val
  apply right_turn _ _ hb (bd i (by omega) (prev i (i+1) (by omega) (by omega) (Or.inr (by omega))))
    (bd (i+2) (by omega) (prev (i+1) (i+2) (by omega) (by omega) (Or.inl (by omega))).symm)
  · by_cases z : i = 0
    · subst i
      have ne := prev 0 1 (by decide) (by omega) (Or.inr many)
      rw [t0] at ne
      have d := mx (t 1) (mem 1 (by omega)) ne.symm
      rw [← ab _ (mem 1 (by omega)),← fm] at d
      simpa [p,f] using (abs_lt.mp d).1
    simpa [p,z,f] using lt i (i+1) (by omega) (by omega) (by omega)
  · simpa [p,f] using lt (i+1) (i+2) (by omega) (by omega) (by omega)

end HellyNumbers.Overlap
