import HellyNumbers.Search.Runtime
import HellyNumbers.Boundary

/-! # Soundness of the bitmask search for large minimal obstructions -/

namespace HellyNumbers.Search
open Finset
variable {N h m k n full : ℕ} {U S : Finset ℕ} {xs : List ℕ}

theorem bits_spec (f : ℕ → Bool) (n a : ℕ) :
    (bits f n).testBit a = true ↔ a < n ∧ f a = true := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases e : n = a
    · subst n; cases b : f a <;> simp
    cases b : f n <;> simp [e,show a < n + 1 ↔ a < n by omega]

theorem row_spec [NeZero N] (u a : ℕ) :
    (row N h u).testBit a = true ↔ a < N ∧ IsUnit (a : ZMod N) ∧
      ((a : ZMod N) * (u : ZMod N)).valMinAbs.natAbs ≤ h := by
  simp only [row,bits_spec,decide_eq_true_eq,ZMod.isUnit_iff_coprime,
    ZMod.valMinAbs_natAbs_eq_min,← Nat.cast_mul,ZMod.val_natCast]

private def Live (N h mask : ℕ) (S : Finset ℕ) (a : ℕ) : Prop :=
  mask.testBit a = true ∧ ∀ i ∈ S, (row N h i).testBit a = true

private theorem sound (pass : check N h m k full xs n = true)
    (rangeS : ∀ i ∈ S, 0 < i ∧ i ≤ k) (nz : full ≠ 0)
    (bad : ∀ a, ¬ Live N h full S a)
    (past : ∀ x ∈ xs, ∃ a, Live N h x S a)
    (future : ∀ i ∈ S, ∃ a, Live N h full (S.erase i) a) :
    n + S.card < m := by
  induction k generalizing n full xs S with
  | zero =>
    exfalso
    apply nz
    apply Nat.eq_of_testBit_eq
    intro a
    have e : full.testBit a ≠ true :=
      fun ok => bad a ⟨ok,fun i hi => by have := rangeS i hi; omega⟩
    simp [Bool.eq_false_iff.mpr e]
  | succ k ih =>
    rw [check] at pass
    split at pass
    · have sub : S ⊆ Icc 1 (k+1) := fun i hi => mem_Icc.mpr (rangeS i hi)
      have b := card_le_card sub
      rw [Nat.card_Icc] at b
      omega
    obtain ⟨take,skip⟩ := Bool.and_eq_true_iff.mp pass
    by_cases mem : k+1 ∈ S
    · let T := S.erase (k+1)
      let v := row N h (k+1)
      let f := full &&& v
      let ys := xs.map (· &&& v)
      have down {x a : ℕ} (ok : Live N h x S a) : Live N h (x &&& v) T a :=
        ⟨by rw [Nat.testBit_and,ok.1,ok.2 _ mem]; rfl,
          fun i hi => ok.2 i (mem_erase.mp hi).2⟩
      have fail (a) : ¬ Live N h f T a := by
        rintro ⟨b,H⟩
        rw [show f = full &&& v from rfl,Nat.testBit_and,Bool.and_eq_true] at b
        apply bad a
        refine ⟨b.1,fun i hi => ?_⟩
        by_cases eq : i = k+1
        · subst i; exact b.2
        exact H i (mem_erase.mpr ⟨eq,hi⟩)
      have old (x) (hx : x ∈ full :: ys) : ∃ a, Live N h x T a := by
        rcases List.mem_cons.mp hx with rfl|hx
        · exact future _ mem
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨a,ok⟩ := past y hy
        exact ⟨a,down ok⟩
      have diff (x) (hx : x ∈ full :: ys) : x ≠ f := by
        obtain ⟨a,ok⟩ := old x hx
        exact fun e => fail a (e ▸ ok)
      have prune : (f == full || ys.any (· == f)) = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne,Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
        rintro (e|⟨x,hx,eq⟩)
        · exact diff full (by simp) e.symm
        exact diff x (by simp [hx]) (beq_iff_eq.mp eq)
      change (if f == full || ys.any (· == f) then true else
        if f == 0 then decide (n+1 < m) else check N h m k f (full::ys) (n+1)) = true at take
      rw [prune,if_neg (by decide : ¬ false = true)] at take
      have sz : T.card + 1 = S.card := card_erase_add_one mem
      have next (i) (hi : i ∈ T) : ∃ a, Live N h f (T.erase i) a := by
        obtain ⟨ne,hs⟩ := mem_erase.mp hi
        obtain ⟨a,b,H⟩ := future i hs
        have fits : v.testBit a = true := H _ (mem_erase.mpr ⟨ne.symm,mem⟩)
        refine ⟨a,by simp [f,Nat.testBit_and,b,fits],fun l hl => ?_⟩
        exact H l (mem_erase.mpr ⟨(mem_erase.mp hl).1,
          (mem_erase.mp (mem_erase.mp hl).2).2⟩)
      by_cases zero : f = 0
      · have empty : T = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨a,b,_⟩ := next i hi
          simp [zero] at b
        simp [zero] at take
        rw [empty,card_empty] at sz
        omega
      rw [if_neg (by simpa using zero : ¬ (f == 0) = true)] at take
      have b := ih take (S := T) (by
        intro i hi
        obtain ⟨ne,hs⟩ := mem_erase.mp hi
        have := rangeS i hs
        omega) zero fail old next
      omega
    exact ih skip (fun i hi => by
      have ne : i ≠ k+1 := fun e => mem (e ▸ hi)
      have := rangeS i hi
      omega) nz bad past future


private def normal (b : (ZMod N)ˣ) (i : ℕ) :=
  (b.val * (i : ZMod N)).valMinAbs.natAbs

private theorem normal_mul [NeZero N] (b : (ZMod N)ˣ) (a : ZMod N) (i : ℕ) :
    (a * (normal b i : ZMod N)).valMinAbs.natAbs =
      (a * b.val * (i : ZMod N)).valMinAbs.natAbs := by
  rw [normal,ZMod.natCast_natAbs_valMinAbs,mul_assoc]
  split <;> simp

private theorem drop_rows [NeZero N] (big : 2 * h < N) (b : (ZMod N)ˣ)
    (ok : Fits N h U) :
    ∃ a, ∀ i ∈ U, (row N h (normal b i)).testBit a = true := by
  obtain ⟨z,⟨v,hv,e⟩,s⟩ := ok
  let d := v * (b⁻¹ : (ZMod N)ˣ).val
  refine ⟨d.val,fun i hi => (row_spec ..).mpr ⟨d.val_lt,?_⟩⟩
  rw [ZMod.natCast_zmod_val,normal_mul]
  refine ⟨hv.mul b⁻¹.isUnit,?_⟩
  have le := s i hi
  rw [show d * b.val = v by simp [d,mul_assoc],
    (ZMod.valMinAbs_spec _ (z i)).mpr ⟨(e i hi).symm,by rw [Set.mem_Ioc]; omega⟩]
  exact le

/-- Normalize by the multiplier for one deletion. All other entries
are distinct members of [1,h]. The exceptional entry is above h. -/
theorem upper_sound (one : 1 < N) (big : 2 * h < N) (pos : 0 < h)
    (bound : upper N h m = true) (c : Critical N h U) : U.card ≤ m := by
  haveI : Fact (1 < N) := ⟨one⟩
  by_cases empty : U = ∅
  · simp [empty]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,⟨_,⟨b,rfl⟩,rep⟩,s⟩ := c.drop k hk
  let S := (U.erase k).image (normal b)
  let u := normal b k
  have norm (i) (hi : i ∈ U.erase k) : normal b i = (z i).natAbs := by
    have le := s i hi
    rw [normal,(ZMod.valMinAbs_spec _ (z i)).mpr
      ⟨(rep i hi).symm,by rw [Set.mem_Ioc]; omega⟩]
  have size : S.card = U.card - 1 := by
    unfold S
    rw [
      card_image_of_injOn,card_erase_of_mem hk]
    intro i hi j hj e
    by_contra ne
    apply c.distinct (mem_erase.mp hi).2 (mem_erase.mp hj).2 ne
      (show Represents N (U.erase k) z from ⟨_,b.isUnit,rep⟩) hi hj
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs,← norm i hi,← norm j hj,e]
  have live (i) (hi : i ∈ U) : IsUnit (b.val * i : ZMod N) :=
    b.isUnit.mul (c.unit i hi)
  have rangeS (i) (hi : i ∈ S) : 0 < i ∧ i ≤ h := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero _).mp
      (live _ (mem_erase.mp hj).2).ne_zero), (norm j hj).le.trans (s j hj)⟩
  have out : h < u := by
    by_contra! small
    apply c.bad
    refine ⟨fun i => (b.val * (i : ZMod N)).valMinAbs,
      ⟨_,b.isUnit,fun i _ => ZMod.coe_valMinAbs _⟩,fun i hi => ?_⟩
    by_cases e : i = k
    · subst i; exact small
    exact (rangeS _ (mem_image_of_mem _ (mem_erase.mpr ⟨e,hi⟩))).2
  have le : u ≤ N / 2 := ZMod.natAbs_valMinAbs_le _
  have pass := List.all_eq_true.mp bound u (List.mem_range.mpr (Nat.lt_succ_of_le le))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at pass
  have nz : row N h u ≠ 0 := by
    obtain ⟨w,hw⟩ := live k hk
    have b1 : (1 : ZMod N).valMinAbs = 1 := (ZMod.valMinAbs_spec _ _).mpr
      ⟨by simp,by rw [Set.mem_Ioc]; omega⟩
    have hit : (row N h u).testBit w⁻¹.val.val = true := by
      refine (row_spec ..).mpr ⟨ZMod.val_lt _,?_⟩
      rw [ZMod.natCast_zmod_val]
      refine ⟨w⁻¹.isUnit,?_⟩
      unfold u
      rw [normal_mul,mul_assoc,← hw,Units.inv_mul,b1]
      simpa using (show 1 ≤ h from pos)
    intro e
    simp [e] at hit
  have bad (a) : ¬ Live N h (row N h u) S a := by
    rintro ⟨base,other⟩
    obtain ⟨_,unit,_⟩ := (row_spec ..).mp base
    apply c.bad
    refine ⟨fun i => ((a : ZMod N) * b.val * i).valMinAbs,
      ⟨_,unit.mul b.isUnit,fun i _ => ZMod.coe_valMinAbs _⟩,fun i hi => ?_⟩
    rw [← normal_mul]
    by_cases e : i = k
    · subst i; exact ((row_spec ..).mp base).2.2
    exact ((row_spec ..).mp (other _ (mem_image_of_mem _ (mem_erase.mpr ⟨e,hi⟩)))).2.2
  have future (i) (hi : i ∈ S) : ∃ a, Live N h (row N h u) (S.erase i) a := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨a,ok⟩ := drop_rows big b (c.drop j (mem_erase.mp hj).2)
    refine ⟨a,ok k (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hk⟩),fun l hl => ?_⟩
    obtain ⟨ne,hS⟩ := mem_erase.mp hl
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hS
    exact ok r (mem_erase.mpr ⟨fun e => ne (congrArg _ e),(mem_erase.mp hr).2⟩)
  have lim := sound (pass.resolve_left out.not_ge) rangeS nz bad (by simp) future
  omega

end HellyNumbers.Search

namespace HellyNumbers.Search

theorem exact_of_search {N h m : ℕ} (one : 1 < N) (big : 2 * h < N) (pos : 0 < h)
    (bound : upper N h m = true) {U : Finset ℕ} (c : Critical N h U) (size : U.card = m) :
    HellyNumber N h m :=
  ⟨fun _ => upper_sound one big pos bound,U,c,size⟩

end HellyNumbers.Search
