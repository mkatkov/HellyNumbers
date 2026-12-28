import HellyNumbers.Arc

/-! # Short progressions in a commutative group

Pairwise containment in translates of a progression puts the family in
one coset of the cyclic subgroup. A choice of exponent coordinates in
that coset turns simultaneous containment into cyclic interval fitting.
-/

namespace HellyNumbers
open Finset

/-- A common translate of the first d+1 powers of x contains the family. -/
def GroupFit {G : Type} [CommGroup G] (x : G) (d : ℕ) (U : Finset ℕ) (a : ℕ → G) : Prop :=
  ∃ t : G, ∀ i ∈ U, ∃ n : ℕ, n ≤ d ∧ a i = t * x ^ n

variable {G : Type} [CommGroup G] {x : G} {d : ℕ} {U : Finset ℕ}
  {a : ℕ → G} {f : ℕ → ℤ}

theorem group_coset_arc {b : G} (pos : ∀ i ∈ U, a i = b * x ^ f i) :
    GroupFit x d U a ↔ ArcFit (orderOf x) d U f := by
  constructor
  · rintro ⟨t,rep⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
    · exact ⟨0,by simp⟩
    obtain ⟨m,_,e⟩ := rep k hk
    have start : b * x ^ (f k - (m : ℤ)) = t := by
      rw [zpow_sub,zpow_natCast,← mul_assoc,← pos k hk,e,mul_inv_cancel_right]
    refine ⟨f k - m, ?_⟩
    intro i hi
    obtain ⟨n,small,v⟩ := rep i hi
    refine ⟨n,by omega,by omega,?_⟩
    rw [sub_sub, orderOf_dvd_sub_iff_zpow_eq_zpow, zpow_add, zpow_natCast]
    apply mul_left_cancel (a := b)
    rw [← mul_assoc, start, ← pos i hi, v]
  rintro ⟨t,rep⟩
  refine ⟨b * x ^ t, ?_⟩
  intro i hi
  obtain ⟨z,l,h,v⟩ := rep i hi
  refine ⟨z.toNat,by omega,?_⟩
  rw [sub_sub, orderOf_dvd_sub_iff_zpow_eq_zpow] at v
  rw [pos i hi, v, zpow_add, ← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg l]

theorem group_arc (pos : ∀ i ∈ U, a i = x ^ f i) :
    GroupFit x d U a ↔ ArcFit (orderOf x) d U f :=
  group_coset_arc (b := 1) (by simpa using pos)

theorem group_local (order : 2 * d < orderOf x)
    (localFit : ∀ V ⊆ U, V.card ≤ (if orderOf x ≤ 3 * d then 3 else 2) →
      GroupFit x d V a) : GroupFit x d U a := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
  · exact ⟨1,by simp⟩
  have sameCoset (i) (hi : i ∈ U) : ∃ e : ℤ, a i = a k * x ^ e := by
    obtain ⟨t,rep⟩ := localFit {k,i} (by simp [insert_subset_iff,hk,hi])
      (card_le_two.trans (by split <;> decide))
    obtain ⟨n,_,hn⟩ := rep i (by simp)
    obtain ⟨m,_,hm⟩ := rep k (by simp)
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [hn,hm,zpow_sub,zpow_natCast,zpow_natCast,mul_assoc,
      mul_left_comm (x ^ m),mul_inv_cancel,mul_one]
  choose! g pos using sameCoset
  apply (group_coset_arc pos).mpr
  apply arc_local order
  intro V sub small
  exact (group_coset_arc (f := g) (fun i hi => pos i (sub hi))).mp (localFit V sub small)

end HellyNumbers
