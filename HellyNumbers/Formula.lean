import HellyNumbers.Lower

/-! # Exact Helly number in the signed interval problem -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

def eligible (N q : ℕ) : Prop := Nat.Prime q ∧ q.Coprime N

theorem infinite_eligible (one : 1 < N) : (setOf (eligible N)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q,le,prime⟩ := Nat.exists_infinite_primes (N + a + 1)
  exact ⟨q,⟨prime,prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega)
    (by omega))⟩,by omega⟩

/-- The product of the second through the j-th primes coprime to N.
The indexing of Nat.nth starts at zero. -/
noncomputable def cost (N j : ℕ) : ℕ :=
  ∏ i ∈ (range j).erase 0, Nat.nth (eligible N) i

def HellyNumber (N h m : ℕ) : Prop :=
  (∀ U, Critical N h U → U.card ≤ m) ∧ ∃ U, Critical N h U ∧ U.card = m

theorem Budget.cost_le {T : Finset ℕ} (b : Budget N h T) (one : 1 < N)
    {j : ℕ} (pos : 0 < j) (le : j ≤ T.card) : cost N j ≤ h := by
  classical
  let p := fun t => t ∈ T
  let f := Nat.nth p
  have fin : (setOf p).Finite := T.finite_toSet
  have card : fin.toFinset = T := by ext; simp [p]
  have mem (i) (hi : i < j) : f i ∈ T :=
    Nat.nth_mem_of_lt_card fin (by rw [card]; omega : i < fin.toFinset.card)
  have inj : Set.InjOn f ↑(range j) := (Nat.nth_injOn fin).mono (by
    intro i hi
    change i < fin.toFinset.card
    rw [card]
    exact lt_of_lt_of_le (mem_range.mp hi) le)
  have lo (i) (hi : i < j) : Nat.nth (eligible N) i ≤ f i := by
    have eq : Nat.count p (f i) = i := Nat.count_nth_of_lt_card_finite fin
      (by rw [card]; omega)
    have prop : eligible N (f i) :=
      ⟨b.prime _ (mem i hi),(ZMod.isUnit_iff_coprime ..).mp (b.unit _ (mem i hi))⟩
    have d : i ≤ Nat.count (eligible N) (f i) := eq.ge.trans <|
      Nat.count_mono_left (p := p) (q := eligible N) (n := f i)
        (fun q _ hq => ⟨b.prime q hq,(ZMod.isUnit_iff_coprime ..).mp (b.unit q hq)⟩)
    exact ((Nat.nth_le_nth (infinite_eligible one)).mpr d).trans_eq (Nat.nth_count prop)
  have sub : ((range j).erase 0).image f ⊆ T.erase (f 0) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have ir := (mem_erase.mp hi).2
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp hi).1 (inj ir (mem_range.mpr pos) e),
      mem i (mem_range.mp ir)⟩
  have upper : (∏ t ∈ ((range j).erase 0).image f, t) ≤ h :=
    (prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (b.prime q (mem_erase.mp hq).2).pos)).trans (b.bound _ (mem 0 pos))
  rw [prod_image (inj.mono (show (↑((range j).erase 0) : Set ℕ) ⊆ ↑(range j)
    from fun _ h => (mem_erase.mp h).2))] at upper
  exact (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi =>
    lo i (mem_range.mp (mem_erase.mp hi).2))).trans upper

theorem initial_budget (one : 1 < N) {j : ℕ} (pos : 0 < j) (fit : cost N j ≤ h) :
    ∃ T, Budget N h T ∧ T.card = j := by
  let f := Nat.nth (eligible N)
  have inf := infinite_eligible one
  have inj := Nat.nth_injective inf
  have mem := Nat.nth_mem_of_infinite inf
  refine ⟨(range j).image f,⟨?_,?_,?_⟩,by rw [card_image_of_injective _ inj,card_range]⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (mem i).1
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (ZMod.isUnit_iff_coprime ..).mpr (mem i).2
  intro q hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  rw [← image_erase inj,prod_image inj.injOn]
  apply le_trans _ fit
  unfold cost
  apply Nat.le_of_mul_le_mul_right _ (mem k).1.pos
  rw [prod_erase_mul _ _ hk,← prod_erase_mul _ _ (mem_range.mpr pos : 0 ∈ range j)]
  exact Nat.mul_le_mul_left _ ((Nat.nth_le_nth inf).mpr (Nat.zero_le k))

/-- If j is the last affordable index, the Helly number is j+1.
This covers every modulus with N > h² and cost N 3 ≤ h. -/
theorem exact_formula (one : 1 < N) (big : h ^ 2 < N) {j : ℕ} (many : 3 ≤ j)
    (fit : cost N j ≤ h) (next : h < cost N (j + 1)) : HellyNumber N h (j + 1) := by
  constructor
  · intro U c
    by_contra! gt
    obtain ⟨T,b,size⟩ := c.upper big one (by omega)
    exact next.not_ge (b.cost_le one (by omega) (by omega))
  obtain ⟨T,b,size⟩ := initial_budget one (by omega) fit
  obtain ⟨U,c,hu⟩ := b.lower big one (by omega)
  exact ⟨U,c,by omega⟩

end HellyNumbers
