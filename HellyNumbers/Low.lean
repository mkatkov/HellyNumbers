import HellyNumbers.ArcGroup
import HellyNumbers.ArcLower
import HellyNumbers.Signs
import HellyNumbers.Translates

/-! # Exact values below the second eligible prime

After quotienting units by sign, every admissible representative belongs
to the initial segment of the powers of the first eligible prime.
-/

namespace HellyNumbers
open Finset
variable {N h : ℕ} {U : Finset ℕ}

noncomputable abbrev firstEligible (N : ℕ) := Nat.nth (eligible N) 0

theorem fits_progression (one : 1 < N) (hp : 0 < h) (second : h < cost N 2)
    (unit : ∀ i ∈ U, IsUnit (i : ZMod N)) :
    Fits N h U ↔ GroupFit (uclass N (firstEligible N)) (Nat.log (firstEligible N) h) U
      (uclass N) := by
  rw [fits_iff]
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨(unsigned N a)⁻¹,?_⟩
    intro i hi
    obtain ⟨n,b,e⟩ := (signed_powers one hp second (a * (unit i hi).unit)).mp
      (Set.mem_iInter₂.mp fit i hi)
    rw [map_mul,← uclass_eq] at e
    exact ⟨n,b,by rw [← e, inv_mul_cancel_left]⟩
  rintro ⟨t,cover⟩
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers (-1 : (ZMod N)ˣ)) t⁻¹
  change unsigned N a = t⁻¹ at ha
  refine ⟨a,Set.mem_iInter₂.mpr ?_⟩
  intro i hi
  obtain ⟨n,b,e⟩ := cover i hi
  apply (signed_powers one hp second (a * (unit i hi).unit)).mpr
  exact ⟨n,b,by rw [map_mul,ha,← uclass_eq,e,inv_mul_cancel_left]⟩

private theorem low_upper [NeZero N] (one : 1 < N) (hp : 0 < h) (second : h < cost N 2)
    (order : 2 * Nat.log (firstEligible N) h < orderOf (uclass N (firstEligible N)))
    (c : Critical N h U) :
    U.card ≤ (if orderOf (uclass N (firstEligible N)) ≤ 3 * Nat.log (firstEligible N) h
      then 3 else 2) := by
  by_contra! large
  apply c.bad
  rw [fits_progression one hp second c.unit]
  apply group_local order
  intro V sub le
  obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card (le.trans_lt large)
  apply (fits_progression one hp second (fun k hk => c.unit k (sub hk))).mp
  exact (c.drop i hi).mono fun k hk => mem_erase.mpr ⟨fun e => miss (e ▸ hk),sub hk⟩

theorem low_formula (one : 1 < N) (first : firstEligible N ≤ h) (second : h < cost N 2)
    (big : h ^ 2 + (h - 1) ^ 2 < N) :
    let d := Nat.log (firstEligible N) h
    let r := orderOf (uclass N (firstEligible N))
    2 * d < r ∧ HellyNumber N h (if r ≤ 3 * d then 3 else 2) := by
  haveI : NeZero N := ⟨by omega⟩
  have q : eligible N (firstEligible N) := Nat.nth_mem_of_infinite (infinite_eligible one) 0
  have q2 := q.1.two_le
  have hp : 0 < h := by omega
  have u := (ZMod.isUnit_iff_coprime ..).mpr q.2
  have l : 1 ≤ (h - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have order := unsigned_order q2 u (Nat.pow_log_le_self _ hp.ne') (by omega)
  refine ⟨order,fun _ c => low_upper one hp second order c,?_⟩
  apply power_lower q2 q.2 (Nat.log_pos q2 first) order
  intro V f ev
  have unit : ∀ i ∈ V, IsUnit (i : ZMod N) := by
    intro i hi
    rw [ev i hi,Nat.cast_pow]
    exact u.pow _
  rw [fits_progression one hp second unit]
  apply group_arc
  intro i hi
  rw [zpow_natCast,← class_pow u,← ev i hi]

private theorem first_lt_second (one : 1 < N) : firstEligible N < cost N 2 := by
  unfold cost
  rw [show (range 2).erase 0 = {1} by decide,prod_singleton]
  exact Nat.nth_strictMono (infinite_eligible one) (by decide : 0 < 1)

theorem fits_single_class (one : 1 < N) (hp : 0 < h) (first : h < firstEligible N)
    (unit : ∀ i ∈ U, IsUnit (i : ZMod N)) :
    Fits N h U ↔ ∃ t : Unsigned N, ∀ i ∈ U, uclass N i = t := by
  rw [fits_progression one hp (first.trans (first_lt_second one)) unit,
    Nat.log_eq_zero_iff.mpr (Or.inl first)]
  simp [GroupFit]

theorem below_first_none (one : 1 < N) (hp : 0 < h) (first : h < firstEligible N)
    [Subsingleton (Unsigned N)] (U : Finset ℕ) : ¬ Critical N h U := by
  intro c
  exact c.bad ((fits_single_class one hp first c.unit).mpr ⟨1,fun _ _ => Subsingleton.elim ..⟩)

theorem below_first_two (one : 1 < N) (hp : 0 < h) (first : h < firstEligible N)
    [Nontrivial (Unsigned N)] : HellyNumber N h 2 := by
  haveI : NeZero N := ⟨by omega⟩
  constructor
  · intro V c
    have order := orderOf_pos (uclass N (firstEligible N))
    have zero := Nat.log_eq_zero_iff.mpr (Or.inl first)
    have bound := low_upper one hp (first.trans (first_lt_second one)) (by omega) c
    rw [if_neg (by omega)] at bound
    exact bound
  obtain ⟨t,ne⟩ := exists_ne (uclass N 1)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers (-1 : (ZMod N)ˣ)) t
  let i := a.val.val
  have cast : (i : ZMod N) = a.val := ZMod.natCast_zmod_val _
  have v : IsUnit (i : ZMod N) := cast.symm ▸ a.isUnit
  have different : uclass N i ≠ uclass N 1 := by
    rw [uclass_eq v,show v.unit = a from Units.ext cast]
    exact ha.symm ▸ ne
  have distinct : i ≠ 1 := fun eq => different (congrArg (uclass N) eq)
  have units : ∀ k ∈ ({i,1} : Finset ℕ), IsUnit (k : ZMod N) := by simp [v]
  refine ⟨{i,1},⟨units,?_,?_⟩,by simp [distinct]⟩
  · rintro fit
    obtain ⟨z,hz⟩ := (fits_single_class one hp first units).mp fit
    exact different ((hz i (by simp)).trans (hz 1 (by simp)).symm)
  intro k hk
  apply (fits_single_class one hp first (fun j hj => units j (mem_erase.mp hj).2)).mpr
  rcases mem_insert.mp hk with rfl|e
  · exact ⟨uclass N 1,by simp [distinct]⟩
  rw [mem_singleton.mp e]
  exact ⟨uclass N i,by simp; grind⟩

end HellyNumbers
