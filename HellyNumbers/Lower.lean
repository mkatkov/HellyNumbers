import HellyNumbers.Upper

/-! # Sharpness by products of distinct unit primes -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

variable {T : Finset ℕ}

private theorem unscale {q : ℕ} (unit : IsUnit (q : ZMod N))
    (ok : ∀ i ∈ U, q ∣ i ∧ i ≤ q * h) : Fits N h U := by
  obtain ⟨v,hv⟩ := unit
  refine ⟨fun i => (i / q : ℕ),⟨↑v⁻¹,v⁻¹.isUnit,?_⟩,?_⟩
  · intro i hi
    apply v.isUnit.mul_left_cancel
    rw [← mul_assoc,Units.mul_inv,one_mul,hv,Int.cast_natCast,← Nat.cast_mul,
      Nat.mul_div_cancel' (ok i hi).1]
  intro i hi
  rw [Int.natAbs_natCast]
  exact Nat.div_le_of_le_mul (ok i hi).2

private theorem unit_prod (u : ∀ q ∈ T, IsUnit (q : ZMod N)) :
    IsUnit ((∏ q ∈ T, q : ℕ) : ZMod N) := by
  rw [Nat.cast_prod]
  exact IsUnit.prod_iff.mpr u

private theorem no_fit {P M C : ℕ} {A : ℕ → ℕ} (big : h ^ 2 < N) (one : 1 < N)
    (prime : ∀ q ∈ T, Nat.Prime q) (prod : P = ∏ q ∈ T, q)
    (nonempty : T.Nonempty) (unit : IsUnit (M : ZMod N))
    (large : h < M) (factor : M = C * P)
    (eq : ∀ q ∈ T, A q * q = P) (short : ∀ q ∈ T, C * q < h) :
    ¬ Fits N h (insert M (T.image A)) := by
  haveI : Fact (1 < N) := ⟨one⟩
  rintro ⟨x,⟨a,ha,rep⟩,sz⟩
  have hm : M ∈ insert M (T.image A) := mem_insert_self ..
  have nz : 0 < (x M).natAbs := Int.natAbs_pos.mpr fun e =>
    (ha.mul unit).ne_zero (by rw [← rep M hm,e,Int.cast_zero])
  have dv (q) (hq : q ∈ T) : C * q ∣ (x M).natAbs := by
    have mem : A q ∈ insert M (T.image A) := mem_insert_of_mem (mem_image_of_mem A hq)
    have rel : C * q * A q = M := by rw [mul_assoc,mul_comm q,eq q hq,factor]
    have d : (N : ℤ) ∣ x M - ↑(C * q) * x (A q) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,rep _ hm,
        rep _ mem,Int.cast_natCast,sub_eq_zero,← rel,Nat.cast_mul]
      ring
    have est : |x M - ↑(C * q) * x (A q)| < (N : ℤ) := by
      apply lt_of_le_of_lt (abs_sub _ _)
      rw [abs_mul,Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.natAbs_natCast]
      have upper := Nat.add_le_add (sz _ hm) (Nat.mul_le_mul_left (C * q) (sz _ mem))
      have bound : h + C * q * h ≤ h ^ 2 := by
        rw [sq,add_comm,← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (short q hq)
      exact_mod_cast upper.trans_lt (bound.trans_lt big)
    have e := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd d est)
    rw [e,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right ..
  obtain ⟨q,hq⟩ := nonempty
  have sub : C ∣ (x M).natAbs := (dvd_mul_right ..).trans (dv q hq)
  have all : P ∣ (x M).natAbs / C := by
    rw [prod]
    exact prod_primes_dvd prime (fun t ht => (Nat.dvd_div_iff_mul_dvd sub).mpr (dv t ht))
  have hi := Nat.le_of_dvd nz ((Nat.dvd_div_iff_mul_dvd sub).mp all)
  rw [← factor] at hi
  exact large.not_ge (hi.trans (sz _ hm))

theorem Budget.lower (b : Budget N h T) (big : h ^ 2 < N) (one : 1 < N)
    (many : 3 ≤ T.card) : ∃ U, Critical N h U ∧ U.card = T.card + 1 := by
  let P := ∏ t ∈ T, t
  let A := fun q => ∏ t ∈ T.erase q, t
  have eq (q) (hq : q ∈ T) : A q * q = P := T.prod_erase_mul _ hq
  have ne := card_pos.mp (by omega : 0 < T.card)
  let r := T.min' ne
  have hr : r ∈ T := min'_mem _ _
  have least (i) (hi : i ∈ T) : r ≤ i := min'_le _ _ hi
  have pos : 0 < P := prod_pos fun t ht => (b.prime t ht).pos
  have ex : ∃ k : ℕ, h < r ^ k * P :=
    ⟨h,(Nat.lt_pow_self (b.prime r hr).one_lt).trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  let C := r ^ Nat.find ex
  let M := C * P
  have large : h < M := Nat.find_spec ex
  have bound : M ≤ r * h := by
    unfold M C
    cases e : Nat.find ex with
    | zero =>
      rw [pow_zero,one_mul,mul_comm]
      exact (eq r hr).symm.le.trans (Nat.mul_le_mul_right _ (b.bound r hr))
    | succ k =>
      have le := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
      rw [pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left r le
  have short (q) (hq : q ∈ T) : C * q < h := by
    obtain ⟨s,hs,t,ht,diff⟩ := one_lt_card.mp
      (show 1 < (T.erase q).card by rw [card_erase_of_mem hq]; omega)
    have e : r < A q := by
      have lt : s < t * s := by
        simpa using Nat.mul_lt_mul_of_pos_right (b.prime t (mem_erase.mp ht).2).one_lt
          (b.prime s (mem_erase.mp hs).2).pos
      have dv : t ∣ ∏ z ∈ (T.erase q).erase s, z :=
        dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨diff.symm,ht⟩)
      have ap : 0 < A q := prod_pos fun i hi => (b.prime i (mem_erase.mp hi).2).pos
      exact (least s (mem_erase.mp hs).2).trans_lt (lt.trans_le (Nat.le_of_dvd ap
        (by unfold A; rw [← (T.erase q).prod_erase_mul _ hs]; exact mul_dvd_mul_right dv _)))
    have pc : 0 < C * q := Nat.mul_pos (pow_pos (b.prime r hr).pos _) (b.prime q hq).pos
    have lt := Nat.mul_lt_mul_of_pos_right e pc
    rw [mul_left_comm (A q) C,eq q hq] at lt
    exact lt_of_mul_lt_mul_left (lt.trans_le bound) (Nat.zero_le r)
  have um : IsUnit (M : ZMod N) := by
    unfold M C P
    rw [Nat.cast_mul,Nat.cast_pow]
    exact ((b.unit r hr).pow _).mul (unit_prod b.unit)
  have outside : M ∉ T.image A := by
    intro he
    obtain ⟨q,hq,e⟩ := mem_image.mp he
    exact large.not_ge (e ▸ b.bound q hq)
  refine ⟨insert M (T.image A),⟨?_,no_fit big one b.prime rfl ne um large rfl eq short,?_⟩,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|mem
    · exact um
    obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
    exact unit_prod fun t ht => b.unit t (mem_erase.mp ht).2
  · intro i hi
    rcases mem_insert.mp hi with e|mem
    · subst i
      rw [erase_insert outside]
      refine ⟨fun j => j,⟨1,isUnit_one,fun _ _ => by simp⟩,?_⟩
      intro j hj
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      rw [Int.natAbs_natCast]
      exact b.bound q hq
    obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
    apply unscale (b.unit q hq)
    intro j hj
    obtain ⟨neq,mem⟩ := mem_erase.mp hj
    rcases mem_insert.mp mem with e|inside
    · subst j
      exact ⟨(dvd_mul_left q (A q)).trans (by rw [eq q hq]; exact dvd_mul_left ..),
        bound.trans (Nat.mul_le_mul_right h (least q hq))⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp inside
    exact ⟨dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨fun e => neq (by rw [e]),hq⟩),
      (b.bound t ht).trans (Nat.le_mul_of_pos_left _ (b.prime q hq).pos)⟩
  rw [card_insert_of_notMem outside,card_image_of_injOn]
  intro i hi j hj e
  have pa : 0 < A i := prod_pos fun t ht => (b.prime t (mem_erase.mp ht).2).pos
  exact Nat.eq_of_mul_eq_mul_left pa ((eq i hi).trans (by rw [e,eq j hj]))

end HellyNumbers
