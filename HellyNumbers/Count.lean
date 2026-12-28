import HellyNumbers.ThresholdFamily

/-! # Enumeration of the primitive representatives at an exact threshold -/

namespace HellyNumbers
open Finset ThresholdChoice
variable {N h j r : ℕ} {W : Finset ℕ}

theorem PrimitiveSet.parametrize (p : PrimitiveSet N h W) (one : 1 < N) (many : 2 ≤ j)
    (size : W.card = j + 1) (ht : h = cost N j) :
    ∃ r t, ThresholdChoice N h j r t ∧ family N h j r t = W := by
  obtain ⟨M,hm,maxi⟩ := exists_max_image W id (card_pos.mp (by omega))
  obtain ⟨r,w,s⟩ := p.threshold one many size ht hm maxi
  choose! u hu using s.coeff
  let t := fun i => if i = 0 then 1 else u i
  have c : ThresholdChoice N h j r t := by
    refine ⟨one,many,ht,s.power,s.small,rfl,?_⟩
    intro i hi
    simp only [t,if_neg (mem_erase.mp hi).1]
    exact ⟨(hu i hi).1,(hu i hi).2.1,(hu i hi).2.2.1⟩
  refine ⟨r,t,c,?_⟩
  have img : (range j).image (row N j r t) = (range j).image w := by
    apply image_congr
    intro i hi
    have eq := (prod_erase_mul (range j) (weight N r) hi).trans c.product
    have div := Nat.eq_div_of_mul_eq_left (lt_trans Nat.zero_lt_one (c.wg i)).ne' eq
    by_cases e : i = 0
    · subst i
      rw [row,div,c.first,mul_one,s.first,weight,if_pos rfl,mul_comm,
        Nat.mul_div_cancel _ (lt_trans Nat.zero_lt_one c.gt)]
    have ir := mem_erase.mpr ⟨e,hi⟩
    rw [row,div,weight,if_neg e,(hu i ir).2.2.2,s.maximum]
    simp [t,e]
  rw [family,img,s.entries,← s.maximum,insert_erase hm]

open Classical in
noncomputable def powers (N : ℕ) : Finset ℕ :=
  (range (Nat.nth (eligible N) 1)).filter
    (fun r => ∃ a : ℕ, 0 < a ∧ r = Nat.nth (eligible N) 0 ^ a)

noncomputable def coefficients (N r i : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.nth (eligible N) i / r)).filter (fun t => t.Coprime N)

abbrev Slots (j : ℕ) := ↥((range j).erase 0)

private def extend (u : Slots j → ℕ) (i : ℕ) : ℕ :=
  if hi : i ∈ (range j).erase 0 then u ⟨i,hi⟩ else 1

private noncomputable def choices (N j : ℕ) : Finset (Σ _ : ℕ, Slots j → ℕ) :=
  (powers N).sigma fun r => Fintype.piFinset (fun i : Slots j => coefficients N r i)

private theorem valid (one : 1 < N) (many : 2 ≤ j) (ht : h = cost N j)
    {z : Σ _ : ℕ, Slots j → ℕ} (hz : z ∈ choices N j) :
    ThresholdChoice N h j z.1 (extend z.2) := by
  classical
  obtain ⟨hr,hu⟩ := mem_sigma.mp hz
  obtain ⟨lt,pow⟩ := mem_filter.mp hr
  refine ⟨one,many,ht,pow,mem_range.mp lt,by simp [extend],?_⟩
  intro i hi
  obtain ⟨b,cop⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hu ⟨i,hi⟩)
  rw [extend,dif_pos hi]
  exact ⟨(mem_Icc.mp b).1,(mem_Icc.mp b).2,cop⟩

/-- The elements are exactly the primitive sets indexing the compatible
classes. When j ≥ 4 every extremal class is compatible for N > h². -/
noncomputable def representatives (N h j : ℕ) : Finset (Finset ℕ) :=
  (choices N j).image (fun z => family N h j z.1 (extend z.2))

theorem mem_representatives (one : 1 < N) (many : 2 ≤ j) (ht : h = cost N j) :
    W ∈ representatives N h j ↔ PrimitiveSet N h W ∧ W.card = j + 1 := by
  classical
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have c := valid one many ht hz
    exact ⟨c.primitive,c.size⟩
  rintro ⟨p,size⟩
  obtain ⟨r,t,c,rfl⟩ := p.parametrize one many size ht
  let u : Slots j → ℕ := fun i => t i
  refine mem_image.mpr ⟨⟨r,u⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr c.small,c.power⟩,
    Fintype.mem_piFinset.mpr ?_⟩,?_⟩
  · intro i
    obtain ⟨a,b,d⟩ := c.coeff i i.property
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,d⟩
  unfold family
  apply congrArg (insert (r*h))
  apply image_congr
  intro i hi
  change row N j r (extend u) i = row N j r t i
  by_cases e : i = 0
  · simp [row,extend,e,c.first]
  rw [row,row,extend,dif_pos (mem_erase.mpr ⟨e,hi⟩)]

theorem threshold_count (one : 1 < N) (many : 2 ≤ j) (ht : h = cost N j) :
    (representatives N h j).card =
      ∑ r ∈ powers N, ∏ i ∈ (range j).erase 0, (coefficients N r i).card := by
  have inj : Set.InjOn (fun z : Σ _ : ℕ, Slots j → ℕ => family N h j z.1 (extend z.2))
      ↑(choices N j) := by
    rintro ⟨r,u⟩ hu ⟨s,v⟩ hv eq
    obtain ⟨rs,same⟩ := (valid one many ht hu).recover (valid one many ht hv) eq
    change r = s at rs
    subst s
    congr 1
    funext i
    have e : extend u i = extend v i := same i (mem_erase.mp i.property).2
    simpa [extend,i.property] using e
  rw [representatives,card_image_of_injOn inj,choices,card_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.card_piFinset]
  exact prod_attach _ (fun i => (coefficients N r i).card)

/-- Counting these representatives counts the signed scaling classes exactly. -/
theorem threshold_classification {U : Finset ℕ} (one : 1 < N) (big : h ^ 2 < N)
    (many : 3 ≤ j) (ht : h = cost N j) (size : U.card = j + 1) :
    Critical N h U ∧ Compatible N h U ↔
      ∃! W, W ∈ representatives N h j ∧ SignedReindex N U W := by
  rw [classification one big (by omega)]
  apply existsUnique_congr
  intro W
  rw [mem_representatives one (by omega) ht]
  exact ⟨fun ⟨p,e⟩ => ⟨⟨p,e.card_eq.trans size⟩,e⟩,fun ⟨⟨p,_⟩,e⟩ => ⟨p,e⟩⟩

end HellyNumbers
