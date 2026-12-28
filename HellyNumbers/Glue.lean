import HellyNumbers.Rigidity

/-! # Gluing witnesses after single deletions -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- A choice of deletion fits whose common restrictions are proportional. -/
def Compatible (N h : ℕ) (U : Finset ℕ) : Prop :=
  ∃ x : ℕ → ℕ → ℤ, (∀ k ∈ U, Represents N (U.erase k) (x k)) ∧
    (∀ k ∈ U, Small h (U.erase k) (x k)) ∧
    ∀ k ∈ U, ∀ l ∈ U, ∀ i ∈ U.erase k, i ∈ U.erase l →
      ∀ j ∈ U.erase k, j ∈ U.erase l → x k i * x l j = x l i * x k j

theorem Critical.compatible (c : Critical N h U) (big : h ^ 2 < N) (one : 1 < N)
    (many : 5 ≤ U.card) : Compatible N h U := by
  haveI : Fact (1 < N) := ⟨one⟩
  choose! x rep small using fun k hk => c.drop k hk
  have nz {k i} (hk : k ∈ U) (hi : i ∈ U.erase k) : x k i ≠ 0 := by
    have v := (rep k hk).unit (fun t ht => c.unit t (mem_erase.mp ht).2) hi
    exact fun e => v.ne_zero (by rw [e,Int.cast_zero])
  have eq {k l i j} (hk : k ∈ U) (hl : l ∈ U)
      (ik : i ∈ U.erase k) (il : i ∈ U.erase l)
      (jk : j ∈ U.erase k) (jl : j ∈ U.erase l) :
      x k i * x l j = x l i * x k j := by
    let V := (U.erase k).erase l
    have sub : V ⊆ U.erase k := erase_subset ..
    have sub' : V ⊆ U.erase l := fun t ht =>
      mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_erase.mp (sub ht)).2⟩
    have sz : 3 ≤ V.card := by
      unfold V
      by_cases mem : l ∈ U.erase k
      · rw [card_erase_of_mem mem,card_erase_of_mem hk]
        omega
      rw [erase_eq_of_notMem mem,card_erase_of_mem hk]
      omega
    exact rigid big sz ((rep k hk).restrict sub) ((rep l hl).restrict sub')
      (fun _ h => small k hk _ (sub h)) (fun _ h => small l hl _ (sub' h))
      (fun _ h => nz hk (sub h))
      (fun _ ha _ hb ne => c.distinct (mem_erase.mp (sub ha)).2
        (mem_erase.mp (sub hb)).2 ne (rep k hk) (sub ha) (sub hb))
      (mem_erase.mpr ⟨(mem_erase.mp il).1,ik⟩) (mem_erase.mpr ⟨(mem_erase.mp jl).1,jk⟩)
  exact ⟨x,rep,small,fun _ hk _ hl _ ik il _ jk jl => eq hk hl ik il jk jl⟩

theorem Critical.glue_of_compatible (c : Critical N h U) (one : 1 < N)
    (many : 4 ≤ U.card) (compat : Compatible N h U) :
    ∃ z : ℕ → ℤ, Represents N U z ∧ ∀ k ∈ U, ∀ i ∈ U.erase k,
      (z i).natAbs ≤ h * (U.erase k).gcd (fun j => (z j).natAbs) := by
  haveI : Fact (1 < N) := ⟨one⟩
  obtain ⟨x,rep,small,agree⟩ := compat
  have eq {k l i j} (hk : k ∈ U) (hl : l ∈ U)
      (ik : i ∈ U.erase k) (il : i ∈ U.erase l)
      (jk : j ∈ U.erase k) (jl : j ∈ U.erase l) :
      x k i * x l j = x l i * x k j := agree k hk l hl i ik il j jk jl
  have nz {k i} (hk : k ∈ U) (hi : i ∈ U.erase k) : x k i ≠ 0 := by
    have v := (rep k hk).unit (fun t ht => c.unit t (mem_erase.mp ht).2) hi
    exact fun e => v.ne_zero (by rw [e,Int.cast_zero])
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by omega : 1 < U.card)
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset ℕ).card < U.card by have := @card_le_two ℕ _ a b; omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have qa := mem_erase.mpr ⟨out.1,hq⟩
  have qb := mem_erase.mpr ⟨out.2,hq⟩
  let z := fun i => if i = a then x b i * x a q else x a i * x b q
  have za {i} (hi : i ∈ U.erase a) : z i = x a i * x b q := if_neg (mem_erase.mp hi).1
  have zb {i} (hi : i ∈ U.erase b) : z i = x b i * x a q := by
    by_cases e : i = a
    · exact if_pos e
    exact (if_neg e).trans (eq ha hb (mem_erase.mpr ⟨e,(mem_erase.mp hi).2⟩) hi qa qb)
  refine ⟨z,?_,?_⟩
  · obtain ⟨u,hu,eu⟩ := rep a ha
    obtain ⟨v,hv,ev⟩ := rep b hb
    refine ⟨u * v * q,(hu.mul hv).mul (c.unit _ hq),fun i hi => ?_⟩
    by_cases e : i = a
    · have ib := mem_erase.mpr ⟨e.symm ▸ ab,hi⟩
      rw [zb ib,Int.cast_mul,ev i ib,eu q qa]
      ring
    have ia := mem_erase.mpr ⟨e,hi⟩
    rw [za ia,Int.cast_mul,eu i ia,ev q qb]
    ring
  intro k hk i hi
  obtain ⟨t,ht,off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({k,a,b} : Finset ℕ).card < U.card by
      have := card_insert_le k ({a,b} : Finset ℕ)
      have := @card_le_two ℕ _ a b
      omega)
  simp only [mem_insert,mem_singleton,not_or] at off
  have tk := mem_erase.mpr ⟨off.1,ht⟩
  have ta := mem_erase.mpr ⟨off.2.1,ht⟩
  have tb := mem_erase.mpr ⟨off.2.2,ht⟩
  have prop (j) (hj : j ∈ U.erase k) :
      (x k t).natAbs * (z j).natAbs = (z t).natAbs * (x k j).natAbs := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul]
    congr 1
    by_cases e : j = a
    · subst j
      have ib := mem_erase.mpr ⟨ab,ha⟩
      rw [zb ib,zb tb,← mul_assoc,← eq hb hk tb tk ib hj]
      ring
    have ja := mem_erase.mpr ⟨e,(mem_erase.mp hj).2⟩
    rw [za ja,za ta,← mul_assoc,eq hk ha tk ta hj ja]
    ring
  have g := gcd_congr (show U.erase k = U.erase k from rfl) prop
  have norm (n : ℕ) : normalize n = n := by simp
  simp only [Finset.gcd_mul_left, norm] at g
  have pos : 0 < (U.erase k).gcd (fun j => (x k j).natAbs) :=
    Nat.pos_of_dvd_of_pos (gcd_dvd tk) (Int.natAbs_pos.mpr (nz hk tk))
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr (nz hk tk))
  rw [prop i hi,mul_left_comm _ h,g]
  exact (Nat.mul_le_mul_left _ (small k hk i hi)).trans
    (by rw [← mul_assoc,mul_comm h]; exact Nat.le_mul_of_pos_right _ pos)

theorem Critical.glue (c : Critical N h U) (big : h ^ 2 < N) (one : 1 < N)
    (many : 5 ≤ U.card) :
    ∃ z : ℕ → ℤ, Represents N U z ∧ ∀ k ∈ U, ∀ i ∈ U.erase k,
      (z i).natAbs ≤ h * (U.erase k).gcd (fun j => (z j).natAbs) := by
  exact c.glue_of_compatible one (by omega) (c.compatible big one many)

end HellyNumbers
