import HellyNumbers.Primorial

/-! # From integer representatives to actual multiplicative translates -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- Allowed multipliers for one index u. For a unit u this is the
multiplicative translate by u⁻¹ of the signed interval in the unit group. -/
def allowed (N h u : ℕ) : Set (ZMod N)ˣ :=
  {a | ∃ z : ℤ, z.natAbs ≤ h ∧ (z : ZMod N) = a.val * u}

theorem fits_iff : Fits N h U ↔ (⋂ u ∈ U, allowed N h u).Nonempty := by
  classical
  constructor
  · rintro ⟨z,⟨a,⟨v,rfl⟩,rep⟩,short⟩
    exact ⟨v,Set.mem_iInter₂.mpr fun i hi => ⟨z i,short i hi,rep i hi⟩⟩
  rintro ⟨v,hv⟩
  have ex : ∀ i ∈ U, ∃ z : ℤ, z.natAbs ≤ h ∧ (z : ZMod N) = v.val * i :=
    fun _ hi => Set.mem_iInter₂.mp hv _ hi
  choose! z sz eq using ex
  exact ⟨z,⟨v.val,v.isUnit,eq⟩,sz⟩

theorem Fits.mono {V : Finset ℕ} (f : Fits N h U) (s : V ⊆ U) : Fits N h V := by
  obtain ⟨x,a,b⟩ := f
  exact ⟨x,a.restrict s,fun _ hi => b _ (s hi)⟩

/-- Both the certificate bound and its sharpness refer to arbitrary
finite families of translates indexed by units. -/
theorem HellyNumber.translates {m : ℕ} (H : HellyNumber N h m) :
    (∀ V : Finset ℕ, (∀ i ∈ V, IsUnit (i : ZMod N)) →
      (⋂ i ∈ V, allowed N h i) = ∅ →
      ∃ W ⊆ V, W.card ≤ m ∧ (⋂ i ∈ W, allowed N h i) = ∅) ∧
    ∃ V : Finset ℕ, (∀ i ∈ V, IsUnit (i : ZMod N)) ∧ V.card = m ∧
      (⋂ i ∈ V, allowed N h i) = ∅ ∧
      ∀ W ⊆ V, W.card < m → (⋂ i ∈ W, allowed N h i).Nonempty := by
  classical
  simp only [← Set.not_nonempty_iff_eq_empty,← fits_iff]
  constructor
  · intro V unit bad
    let C := V.powerset.filter (fun W => ¬ Fits N h W)
    obtain ⟨W,hw,best⟩ := exists_min_image C card
      ⟨V,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
    obtain ⟨sub,none⟩ := mem_filter.mp hw
    have inc := mem_powerset.mp sub
    refine ⟨W,inc,H.1 W ⟨fun i hi => unit i (inc hi),none,?_⟩,none⟩
    intro i hi
    by_contra fail
    exact (card_erase_lt_of_mem hi).not_ge
      (best _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans inc),fail⟩))
  obtain ⟨V,c,rfl⟩ := H.2
  refine ⟨V,c.unit,rfl,c.bad,fun W sub lt => ?_⟩
  obtain ⟨i,hi,off⟩ := exists_mem_notMem_of_card_lt_card lt
  exact (c.drop i hi).mono fun j hj => mem_erase.mpr ⟨fun e => off (e ▸ hj),sub hj⟩

end HellyNumbers
