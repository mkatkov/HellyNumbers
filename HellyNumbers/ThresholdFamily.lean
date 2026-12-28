import HellyNumbers.Threshold

/-! # Realization of threshold parameters -/

namespace HellyNumbers
open Finset
variable {N h j r : ℕ} {t : ℕ → ℕ}

/-- The zero-th coefficient is fixed, and all other coefficients are
bounded independently. -/
structure ThresholdChoice (N h j r : ℕ) (t : ℕ → ℕ) : Prop where
  one : 1 < N
  many : 2 ≤ j
  height : h = cost N j
  power : ∃ a : ℕ, 0 < a ∧ r = Nat.nth (eligible N) 0 ^ a
  small : r < Nat.nth (eligible N) 1
  first : t 0 = 1
  coeff : ∀ i ∈ (range j).erase 0, 1 ≤ t i ∧ t i ≤ Nat.nth (eligible N) i / r ∧
    (t i).Coprime N

namespace ThresholdChoice

noncomputable def weight (N r i : ℕ) := if i = 0 then r else Nat.nth (eligible N) i

noncomputable def row (N j r : ℕ) (t : ℕ → ℕ) (i : ℕ) :=
  (∏ k ∈ (range j).erase i, weight N r k) * t i

noncomputable def family (N h j r : ℕ) (t : ℕ → ℕ) :=
  insert (r*h) ((range j).image (row N j r t))

theorem base (c : ThresholdChoice N h j r t) : 0 ∈ range j :=
  mem_range.mpr (by have := c.many; omega)

theorem el (c : ThresholdChoice N h j r t) (i : ℕ) :
    eligible N (Nat.nth (eligible N) i) := Nat.nth_mem_of_infinite (infinite_eligible c.one) i

theorem gt (c : ThresholdChoice N h j r t) : 1 < r := by
  obtain ⟨a,pa,eq⟩ := c.power
  rw [eq]
  exact one_lt_pow₀ (c.el 0).1.one_lt pa.ne'

theorem pos (c : ThresholdChoice N h j r t) : 0 < h := by
  rw [c.height]
  exact prod_pos fun i _ => (c.el i).1.pos

theorem product (c : ThresholdChoice N h j r t) :
    (∏ i ∈ range j, weight N r i) = r*h := by
  rw [← mul_prod_erase _ _ c.base, show weight N r 0 = r by simp [weight], c.height]
  congr 1
  exact prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1

theorem unit (c : ThresholdChoice N h j r t) (i : ℕ) :
    (weight N r i).Coprime N := by
  unfold weight
  split
  · obtain ⟨a,_,eq⟩ := c.power
    rw [eq]
    exact (c.el 0).2.pow_left _
  exact (c.el _).2

theorem cop (c : ThresholdChoice N h j r t) {i k : ℕ} (ne : i ≠ k) :
    (weight N r i).Coprime (weight N r k) := by
  have diff := (Nat.coprime_primes (c.el i).1 (c.el k).1).mpr
    ((Nat.nth_injective (infinite_eligible c.one)).ne ne)
  obtain ⟨a,_,eq⟩ := c.power
  unfold weight
  split_ifs with hi hk
  · exact False.elim (ne (hi.trans hk.symm))
  · subst i
    rw [eq]
    exact diff.pow_left _
  · subst k
    rw [eq]
    exact diff.pow_right _
  exact diff

theorem wg (c : ThresholdChoice N h j r t) (i : ℕ) : 1 < weight N r i := by
  unfold weight
  split
  · exact c.gt
  exact (c.el i).1.one_lt

theorem factors (c : ThresholdChoice N h j r t) {i : ℕ} (hi : i ∈ range j) :
    (t i).Coprime N ∧ (weight N r i).Coprime (t i) ∧ r * t i ≤ weight N r i := by
  by_cases e : i = 0
  · simp [e,c.first,weight]
  rw [weight,if_neg e]
  obtain ⟨p,b,u⟩ := c.coeff i (mem_erase.mpr ⟨e,hi⟩)
  have le := (Nat.le_div_iff_mul_le (lt_trans Nat.zero_lt_one c.gt)).mp b
  have lt := lt_of_lt_of_le (show t i < t i * r from
    lt_mul_of_one_lt_right (show 0 < t i from p) c.gt) le
  exact ⟨u,(c.el i).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt p lt),
    (mul_comm ..).le.trans le⟩

theorem misses (c : ThresholdChoice N h j r t) {i : ℕ} (hi : i ∈ range j) :
    (weight N r i).Coprime (row N j r t i) := by
  exact Nat.Coprime.mul_right
    (Nat.Coprime.prod_right fun k hk => c.cop (Ne.symm (mem_erase.mp hk).1))
    (c.factors hi).2.1

theorem divides {i k : ℕ} (hi : i ∈ range j) (ne : i ≠ k) :
    weight N r i ∣ row N j r t k :=
  dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hi⟩)) _

theorem short (c : ThresholdChoice N h j r t) {i : ℕ} (hi : i ∈ range j) :
    row N j r t i ≤ h := by
  apply Nat.le_of_mul_le_mul_left _ (lt_trans Nat.zero_lt_one c.gt)
  unfold row
  rw [mul_left_comm, ← c.product, ← prod_erase_mul _ _ hi]
  exact Nat.mul_le_mul_left _ (c.factors hi).2.2

theorem inj (c : ThresholdChoice N h j r t) : Set.InjOn (row N j r t) ↑(range j) := by
  intro i hi k _ eq
  by_contra ne
  exact (c.wg i).ne' ((c.misses hi).eq_one_of_dvd (by rw [eq]; exact divides hi ne))

theorem maximum (c : ThresholdChoice N h j r t) :
    h < r * h ∧ ∀ a ∈ family N h j r t, a ≤ r * h := by
  have gt := lt_mul_of_one_lt_left c.pos c.gt
  refine ⟨gt,fun a ha => ?_⟩
  rcases mem_insert.mp ha with rfl|mem
  · exact le_rfl
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  exact (c.short hi).trans gt.le

theorem size (c : ThresholdChoice N h j r t) : (family N h j r t).card = j + 1 := by
  have out : r * h ∉ (range j).image (row N j r t) := by
    intro mem
    obtain ⟨i,hi,e⟩ := mem_image.mp mem
    exact c.maximum.1.not_ge (e ▸ c.short hi)
  rw [family,card_insert_of_notMem out,card_image_of_injOn c.inj,card_range]

theorem primitive (c : ThresholdChoice N h j r t) :
    PrimitiveSet N h (family N h j r t) := by
  let W := family N h j r t
  have large := c.maximum.1
  have prodUnit : (r * h).Coprime N := by
    rw [← c.product]
    exact Nat.Coprime.prod_left fun i _ => c.unit i
  have maxmem : r * h ∈ W := mem_insert_self ..
  refine ⟨?_,?_,⟨_,maxmem,large⟩,?_⟩
  · intro a ha
    apply (ZMod.isUnit_iff_coprime ..).mpr
    rcases mem_insert.mp ha with rfl|mem
    · exact prodUnit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    exact Nat.Coprime.mul_left (Nat.Coprime.prod_left fun k _ => c.unit k) (c.factors hi).1
  · let d := W.gcd id
    have dv : d ∣ r * h := Finset.gcd_dvd (f := id) maxmem
    apply Nat.Coprime.eq_one_of_dvd _ dv
    rw [← c.product]
    apply Nat.Coprime.prod_right
    intro i hi
    have drow : d ∣ row N j r t i := Finset.gcd_dvd (f := id)
      (show row N j r t i ∈ W from mem_insert_of_mem (mem_image_of_mem _ hi))
    exact ((c.misses hi).of_dvd_right drow).symm
  intro k hk w hw
  obtain ⟨ne,mem⟩ := mem_erase.mp hw
  have pos : 0 < w := by
    rcases mem_insert.mp mem with rfl|m
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    by_contra! hz
    exact (c.wg i).ne' ((c.misses hi).eq_one_of_dvd (by rw [Nat.eq_zero_of_le_zero hz]; simp))
  have gd : 0 < (W.erase k).gcd id := Nat.pos_of_dvd_of_pos
    (Finset.gcd_dvd (f := id) hw) pos
  rcases mem_insert.mp hk with e|m
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left (e ▸ ne))
    exact (c.short hi).trans (Nat.le_mul_of_pos_right _ gd)
  obtain ⟨i,hi,eq⟩ := mem_image.mp m
  have dv : weight N r i ∣ (W.erase k).gcd id := by
    apply Finset.dvd_gcd
    intro a ha
    obtain ⟨off,inside⟩ := mem_erase.mp ha
    rcases mem_insert.mp inside with rfl|inside
    · change weight N r i ∣ r * h
      rw [← c.product]
      exact dvd_prod_of_mem _ hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp inside
    exact divides hi (fun e => off (e ▸ eq))
  have le : r ≤ weight N r i := by
    by_cases z : i = 0
    · simp [weight,z]
    rw [weight,if_neg z]
    exact c.small.le.trans ((Nat.nth_le_nth (infinite_eligible c.one)).mpr (by omega))
  exact (c.maximum.2 w mem).trans (by rw [mul_comm h]
                                      exact Nat.mul_le_mul_right _ (le.trans (Nat.le_of_dvd gd dv)))

theorem recover {s : ℕ} {u : ℕ → ℕ} (c : ThresholdChoice N h j r t)
    (d : ThresholdChoice N h j s u) (eq : family N h j r t = family N h j s u) :
    r = s ∧ ∀ i ∈ range j, t i = u i := by
  have same : r = s := Nat.eq_of_mul_eq_mul_right c.pos (le_antisymm
    (d.maximum.2 _ (eq ▸ (show r * h ∈ family N h j r t from mem_insert_self ..)))
    (c.maximum.2 _ (eq.symm ▸ (show s * h ∈ family N h j s u from mem_insert_self ..))))
  subst s
  refine ⟨rfl,fun i hi => ?_⟩
  have m : row N j r t i ∈ family N h j r u := by
    rw [← eq]
    exact mem_insert_of_mem (mem_image_of_mem _ hi)
  have ne := (c.short hi).trans_lt c.maximum.1
  obtain ⟨k,_,e⟩ := mem_image.mp ((mem_insert.mp m).resolve_left ne.ne)
  have same : i = k := by
    by_contra diff
    exact (c.wg i).ne' ((c.misses hi).eq_one_of_dvd (by rw [← e]; exact divides hi diff))
  subst k
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun l _ => lt_trans Nat.zero_lt_one (c.wg l)) e.symm

end ThresholdChoice
end HellyNumbers
