import HellyNumbers.Classification
import HellyNumbers.Primorial

/-! # Common divisors of a largest coordinate and any other coordinate

Reserve one deletion gcd to apply the height bound. A prime factor of
each remaining deletion gcd gives a distinct factor of a common divisor.
-/

namespace HellyNumbers
open Finset

private theorem firstProduct_le_primes {T : Finset ℕ} (prime : ∀ t ∈ T, Nat.Prime t) :
    firstProduct T.card ≤ ∏ t ∈ T, t := by
  classical
  let f := Nat.nth (fun t => t ∈ T)
  have fin : (setOf (fun t => t ∈ T)).Finite := T.finite_toSet
  have card : fin.toFinset = T := by ext; simp
  have mem (i) (hi : i ∈ range T.card) : f i ∈ T :=
    Nat.nth_mem_of_lt_card fin (by rw [card]; exact mem_range.mp hi : i < fin.toFinset.card)
  have inj : Set.InjOn f ↑(range T.card) := (Nat.nth_injOn fin).mono (by
    intro i hi
    change i < fin.toFinset.card
    rw [card]
    exact mem_range.mp hi)
  have sub : (range T.card).image f ⊆ T := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem i hi
  have upper : (∏ t ∈ (range T.card).image f, t) ≤ ∏ t ∈ T, t :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (prime q hq).pos)
  rw [prod_image inj] at upper
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) ?_).trans upper
  intro i hi
  have rank : Nat.count (fun t => t ∈ T) (f i) = i :=
    Nat.count_nth_of_lt_card_finite fin (by rw [card]; exact mem_range.mp hi)
  have le : i ≤ Nat.count Nat.Prime (f i) :=
    rank.ge.trans (Nat.count_mono_left (fun t _ ht => prime t ht))
  exact ((Nat.nth_le_nth Nat.infinite_setOf_prime).mpr le).trans_eq
    (Nat.nth_count (prime _ (mem i hi)))

/-- The common divisor can include a whole deletion gcd and one prime
for each of the other deletions that retain both coordinates. -/
theorem PrimitiveLift.privateProduct {N h : ℕ} {U : Finset ℕ} {x : ℕ → ℤ}
    (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    {s i : ℕ} (hs : s ∈ U) (maxi : ∀ l ∈ U, (x l).natAbs ≤ (x s).natAbs)
    (hi : i ∈ U) (ne : i ≠ s) :
    ∃ Q : ℕ, 0 < Q ∧ Q ∣ (x s).natAbs ∧ Q ∣ (x i).natAbs ∧
      (x s).natAbs * firstProduct (U.card - 3) ≤ h * Q := by
  let d := fun k => (U.erase k).gcd (fun t => (x t).natAbs)
  obtain ⟨a,ha,large⟩ := p.large
  have gt := large.trans_le (maxi a ha)
  let V := (U.erase s).erase i
  have card : V.card = U.card - 2 := by
    rw [show V = (U.erase s).erase i from rfl, card_erase_of_mem (mem_erase.mpr ⟨ne,hi⟩),
      card_erase_of_mem hs]
    omega
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < V.card by omega)
  have info {k} (hk : k ∈ V) : k ≠ i ∧ k ≠ s ∧ k ∈ U := by
    simpa [V] using hk
  have bound (k) (hk : k ∈ V) : (x s).natAbs ≤ h * d k :=
    p.bound _ (info hk).2.2 _ (mem_erase.mpr ⟨(info hk).2.1.symm,hs⟩)
  let A := V.erase l
  let q := fun k => (d k).minFac
  have prime (k) (hk : k ∈ A) : Nat.Prime (q k) := by
    apply Nat.minFac_prime
    intro e
    have b := bound k (mem_erase.mp hk).2
    rw [e,mul_one] at b
    exact gt.not_ge b
  let T := A.image q
  have inj : Set.InjOn q ↑A := by
    intro k hk m hm e
    by_contra diff
    apply (prime k hk).not_dvd_one
    rw [← (p.coprime diff).gcd_eq_one]
    exact Nat.dvd_gcd (Nat.minFac_dvd _) (by rw [e]; exact Nat.minFac_dvd _)
  have size : T.card = U.card - 3 := by
    rw [show T = A.image q from rfl,card_image_of_injOn inj,
      show A = V.erase l from rfl,card_erase_of_mem hl,card]
    omega
  have tp (t) (ht : t ∈ T) : Nat.Prime t := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact prime k hk
  let P := ∏ t ∈ T, t
  have cop : (d l).Coprime P := by
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact (p.coprime (mem_erase.mp hk).1.symm).of_dvd_right (Nat.minFac_dvd _)
  have div (j) (hj : j ∈ U) (avoid : ∀ k ∈ V, k ≠ j) :
      d l * P ∣ (x j).natAbs := by
    have dk (k) (hk : k ∈ V) : d k ∣ (x j).natAbs :=
      gcd_dvd (mem_erase.mpr ⟨(avoid k hk).symm,hj⟩)
    refine cop.mul_dvd_of_dvd_of_dvd (dk l hl) (prod_primes_dvd tp ?_)
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact (Nat.minFac_dvd _).trans (dk k (mem_erase.mp hk).2)
  have ds := div s hs (fun _ hk => (info hk).2.1)
  refine ⟨_,Nat.pos_of_dvd_of_pos ds (Int.natAbs_pos.mpr (p.nonzero one hs)),ds,
    div i hi (fun _ hk => (info hk).1),?_⟩
  rw [← size,← mul_assoc]
  exact Nat.mul_le_mul (bound l hl) (firstProduct_le_primes tp)

end HellyNumbers
