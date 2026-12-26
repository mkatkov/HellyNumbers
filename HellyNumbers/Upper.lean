import HellyNumbers.Glue

/-! # Private prime divisors bound the size of any minimal obstruction -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U : Finset ℕ}

/-- The largest product obtained by omitting one prime is obtained by
omitting the smallest. This formulation avoids choosing an ordering. -/
structure Budget (N h : ℕ) (T : Finset ℕ) : Prop where
  prime : ∀ q ∈ T, Nat.Prime q
  unit : ∀ q ∈ T, IsUnit (q : ZMod N)
  bound : ∀ q ∈ T, (∏ t ∈ T.erase q, t) ≤ h

theorem prod_primes_dvd {T : Finset ℕ} {b : ℕ} (p : ∀ t ∈ T, Nat.Prime t)
    (dv : ∀ t ∈ T, t ∣ b) : (∏ t ∈ T, t) ∣ b := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have p' := fun t (ht : t ∈ T) => p t (mem_insert_of_mem ht)
    have pa := p a (mem_insert_self ..)
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (dv a (mem_insert_self ..))
      (ih p' (fun t ht => dv t (mem_insert_of_mem ht)))
    exact Nat.Coprime.prod_right fun t ht =>
      (Nat.coprime_primes pa (p' t ht)).mpr (fun e => ha (e.symm ▸ ht))

theorem Critical.large (c : Critical N h U) {z : ℕ → ℤ} (rep : Represents N U z)
    {k : ℕ} (hk : k ∈ U) (largest : ∀ i ∈ U, (z i).natAbs ≤ (z k).natAbs) :
    h * U.gcd (fun i => (z i).natAbs) < (z k).natAbs := by
  by_contra! small
  let g := U.gcd (fun i => (z i).natAbs)
  have dv (i) (hi : i ∈ U) : (g : ℤ) ∣ z i := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd hi
  have unit := rep.unit c.unit hk
  have ug : IsUnit (g : ZMod N) := by
    obtain ⟨b,hb⟩ := dv k hk
    rw [hb,Int.cast_mul,Int.cast_natCast] at unit
    exact isUnit_of_dvd_unit (dvd_mul_right ..) unit
  have pos : 0 < g := by
    by_contra! h
    have eq : g = 0 := by omega
    have zero (i) (hi : i ∈ U) : z i = 0 := by simpa [eq] using dv i hi
    exact c.bad ⟨z,rep,fun i hi => by simp [zero i hi]⟩
  choose! y hy using dv
  obtain ⟨a,ha,ea⟩ := rep
  obtain ⟨v,hv⟩ := ug
  apply c.bad
  refine ⟨y,⟨↑(v⁻¹) * a,(v⁻¹).isUnit.mul ha,?_⟩,?_⟩
  · intro i hi
    apply (show IsUnit (g : ZMod N) from ⟨v,hv⟩).mul_left_cancel
    rw [← Int.cast_natCast (R := ZMod N) g,← Int.cast_mul,← hy i hi,ea i hi,
        Int.cast_natCast,← mul_assoc,← mul_assoc,← hv,Units.mul_inv,one_mul]
  intro i hi
  have le := (largest i hi).trans small
  rw [hy i hi,Int.natAbs_mul,Int.natAbs_natCast,mul_comm h] at le
  exact Nat.le_of_mul_le_mul_left le pos

theorem Critical.upper (c : Critical N h U) (big : h ^ 2 < N) (one : 1 < N)
    (many : 5 ≤ U.card) : ∃ T, Budget N h T ∧ T.card + 1 = U.card := by
  obtain ⟨z,rep,le⟩ := c.glue big one many
  let f := fun i => (z i).natAbs
  obtain ⟨k,hk,maxi⟩ := exists_max_image U f (card_pos.mp (by omega))
  let g := U.gcd f
  let D := fun i => (U.erase i).gcd f
  let I := U.erase k
  have large : h * g < f k := c.large rep hk maxi
  have pos : 0 < g := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hk) (by omega : 0 < f k)
  have gd (i) : g ∣ D i := Finset.dvd_gcd fun _ h => Finset.gcd_dvd (mem_erase.mp h).2
  have kd (i) (hi : i ∈ I) : D i ∣ f k :=
    Finset.gcd_dvd (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hi).1,hk⟩)
  have lim (i) (hi : i ∈ I) : f k ≤ h * D i :=
    le i (mem_erase.mp hi).2 k (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hi).1,hk⟩)
  have pick (i) (hi : i ∈ I) : ∃ q, Nat.Prime q ∧ g * q ∣ D i := by
    have ne : D i / g ≠ 1 := by
      intro eq
      have same := Nat.mul_div_cancel' (gd i)
      rw [eq,mul_one] at same
      exact large.not_ge (by rw [same]; exact lim i hi)
    obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨q,p,(Nat.dvd_div_iff_mul_dvd (gd i)).mp d⟩
  choose! q prime div using pick
  have privatePrime (i) (hi : i ∈ I) (j) (ne : i ≠ j) : ¬ g * q i ∣ D j := by
    intro d
    have bad : g * q i ∣ g := by
      apply Finset.dvd_gcd
      intro t ht
      by_cases e : t = i
      · exact d.trans (Finset.gcd_dvd (mem_erase.mpr ⟨e ▸ ne,ht⟩))
      exact (div i hi).trans (Finset.gcd_dvd (mem_erase.mpr ⟨e,ht⟩))
    exact (prime i hi).not_dvd_one (Nat.dvd_of_mul_dvd_mul_left pos (by simpa using bad))
  have inj : Set.InjOn q ↑I := fun i hi j hj e => by
    by_contra ne
    exact privatePrime i hi j ne (by rw [e]; exact div j hj)
  have pt : ∀ t ∈ I.image q, Nat.Prime t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact prime _ hi
  refine ⟨I.image q,⟨pt,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have d : q i ∣ f k := (dvd_mul_left ..).trans ((div i hi).trans (kd i hi))
    have dd : (q i : ℤ) ∣ z k := by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
      exact d
    obtain ⟨b,hb⟩ := dd
    have u := rep.unit c.unit hk
    rw [hb,Int.cast_mul,Int.cast_natCast] at u
    exact isUnit_of_dvd_unit (dvd_mul_right ..) u
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have bound : f k / D j ≤ h := Nat.div_le_of_le_mul (by rw [mul_comm]; exact lim j hj)
    refine (Nat.le_of_dvd ?_ (prod_primes_dvd
      (fun _ hx => pt _ (mem_erase.mp hx).2) ?_)).trans bound
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) (kd j hj))
        (Nat.pos_of_dvd_of_pos (kd j hj) (by omega))
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    have cop : Nat.Coprime (q i) (D j / g) := (prime i hi).coprime_iff_not_dvd.mpr
      (fun d => privatePrime i hi j (fun e => ne (by rw [e]))
        ((Nat.dvd_div_iff_mul_dvd (gd j)).mp d))
    apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left pos
    rw [← mul_assoc,Nat.mul_div_cancel' (gd j),Nat.mul_div_cancel' (kd j hj)]
    exact (div i hi).trans (kd i hi)
  rw [card_image_of_injOn inj,show I = U.erase k from rfl,card_erase_of_mem hk]
  omega

end HellyNumbers
