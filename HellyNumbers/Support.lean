import HellyNumbers.Compatible
import HellyNumbers.Formula

/-! # Minimum support of a bounded Bézout identity

Indices label entries, so even repeated coefficients are allowed.
The support number maximizes, over gcd-one rows, the least number
of entries needed in an integer linear combination equal to one.
-/

namespace HellyNumbers
open Finset

variable {N h j : ℕ} {U T : Finset ℕ} {a : ℕ → ℕ}

/-- A bounded positive row of units with collective gcd one. -/
structure BoundedRow (N h : ℕ) (U : Finset ℕ) (a : ℕ → ℕ) : Prop where
  pos : ∀ i ∈ U, 0 < a i
  small : ∀ i ∈ U, a i ≤ h
  unit : ∀ i ∈ U, IsUnit (a i : ZMod N)
  primitive : U.gcd a = 1

/-- Every coordinate is needed to achieve gcd one. -/
structure EssentialRow (N h : ℕ) (U : Finset ℕ) (a : ℕ → ℕ)
    : Prop extends BoundedRow N h U a where
  essential : ∀ i ∈ U, (U.erase i).gcd a ≠ 1

/-- Bézout identity on a specified set of allowed indices. -/
def BezoutOn (U : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ z : ℕ → ℤ, (∑ i ∈ U, (a i : ℤ) * z i) = 1

theorem bezoutOn_iff : BezoutOn U a ↔ U.gcd a = 1 := by
  constructor
  · rintro ⟨z,e⟩
    apply Nat.dvd_one.mp
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_one,← e]
    exact Finset.dvd_sum fun i hi =>
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hi)) _
  intro primitive
  let f := fun i => (a i : ℤ)
  have d : (U.gcd f).natAbs ∣ U.gcd a := by
    apply Finset.dvd_gcd
    intro i hi
    simpa only [f,Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (f := f) hi))
  rw [primitive] at d
  have div : U.gcd f ∣ (1 : ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using d)
  obtain ⟨c,hc⟩ := div
  obtain ⟨z,hz⟩ := U.gcd_eq_sum_mul f
  refine ⟨fun i => z i * c,?_⟩
  rw [hc,hz,sum_mul]
  simp only [f,mul_assoc]

/-- Sharp uniform size of a set supporting a Bézout identity. -/
def SupportNumber (N h j : ℕ) : Prop :=
  (∀ U a, BoundedRow N h U a → ∃ V ⊆ U, V.card ≤ j ∧ BezoutOn V a) ∧
  ∃ U a, BoundedRow N h U a ∧ ∀ V ⊆ U, BezoutOn V a → j ≤ V.card

theorem EssentialRow.full (row : EssentialRow N h U a)
    {V : Finset ℕ} (sub : V ⊆ U) (ok : BezoutOn V a) : V = U := by
  refine Subset.antisymm sub fun i hi => ?_
  by_contra miss
  apply row.essential i hi
  apply Nat.dvd_one.mp
  rw [← bezoutOn_iff.mp ok]
  exact Finset.dvd_gcd fun k hk => Finset.gcd_dvd
    (mem_erase.mpr ⟨fun e => miss (e ▸ hk),sub hk⟩)

theorem BoundedRow.minimize (row : BoundedRow N h U a) :
    ∃ V ⊆ U, EssentialRow N h V a := by
  let S := U.powerset.filter fun V => V.gcd a = 1
  have mem : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),row.primitive⟩
  obtain ⟨V,hv,best⟩ := exists_min_image S card ⟨U,mem⟩
  obtain ⟨inU,g⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp inU
  refine ⟨V,sub,⟨⟨fun i hi => row.pos i (sub hi),fun i hi => row.small i (sub hi),
    fun i hi => row.unit i (sub hi),g⟩,?_⟩⟩
  intro i hi e
  exact (card_erase_lt_of_mem hi).not_ge (best _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans sub),e⟩))

/-- Each entry of an indispensable row omits a prime dividing all the rest. -/
theorem EssentialRow.budget (row : EssentialRow N h U a) (many : 2 ≤ U.card) :
    ∃ T, Budget N h T ∧ T.card = U.card := by
  choose! q prime div using fun i hi => Nat.exists_prime_and_dvd (row.essential i hi)
  have divides {i k} (hi : i ∈ U) (hk : k ∈ U) (ne : k ≠ i) : q i ∣ a k :=
    (div i hi).trans (Finset.gcd_dvd (mem_erase.mpr ⟨ne,hk⟩))
  have misses (i) (hi : i ∈ U) : ¬ q i ∣ a i := by
    intro d
    apply (prime i hi).not_dvd_one
    rw [← row.primitive]
    apply Finset.dvd_gcd
    intro k hk
    by_cases e : k = i
    · exact e.symm ▸ d
    exact divides hi hk e
  have inj : Set.InjOn q ↑U := by
    intro i hi k hk e
    by_contra ne
    exact misses k hk (by rw [← e]; exact divides hi hk (Ne.symm ne))
  have pt : ∀ t ∈ U.image q, Nat.Prime t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact prime i hi
  refine ⟨U.image q,⟨pt,?_,?_⟩,card_image_of_injOn inj⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (U.erase i).card by
      rw [card_erase_of_mem hi]; omega)
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    exact isUnit_of_dvd_unit (map_dvd (Nat.castRingHom (ZMod N)) (divides hi mem ne))
      (row.unit k mem)
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  refine (Nat.le_of_dvd (row.pos i hi) (prod_primes_dvd
    (fun _ hx => pt _ (mem_erase.mp hx).2) ?_)).trans (row.small i hi)
  intro x hx
  obtain ⟨ne,mem⟩ := mem_erase.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
  exact divides hk hi (fun e => ne (by rw [e]))

/-- The complementary products of eligible primes require full support. -/
theorem Budget.essentialRow (b : Budget N h T) (ne : T.Nonempty) :
    EssentialRow N h T (fun q => ∏ t ∈ T.erase q, t) := by
  let a := fun q => ∏ t ∈ T.erase q, t
  refine ⟨⟨fun i _ => prod_pos fun t ht => (b.prime t (mem_erase.mp ht).2).pos,
    b.bound,?_,?_⟩,?_⟩
  · intro i hi
    rw [Nat.cast_prod]
    exact IsUnit.prod_iff.mpr fun t ht => b.unit t (mem_erase.mp ht).2
  · by_contra bad
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd bad
    have divides (i) (hi : i ∈ T) : p ∣ a i := d.trans (Finset.gcd_dvd hi)
    have mem (i) (hi : i ∈ T) : p ∈ T.erase i := by
      obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp (divides i hi)
      rwa [(Nat.prime_dvd_prime_iff_eq hp (b.prime q (mem_erase.mp hq).2)).mp dq]
    obtain ⟨i,hi⟩ := ne
    exact notMem_erase p T (mem p (mem_erase.mp (mem i hi)).2)
  intro i hi e
  apply (b.prime i hi).not_dvd_one
  rw [← e]
  apply Finset.dvd_gcd
  intro k hk
  exact dvd_prod_of_mem (fun t => t) (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hi⟩)

theorem support_formula (one : 1 < N) (pos : 0 < j)
    (fit : cost N j ≤ h) (next : h < cost N (j + 1)) : SupportNumber N h j := by
  constructor
  · intro U a row
    obtain ⟨V,sub,r⟩ := row.minimize
    refine ⟨V,sub,?_,bezoutOn_iff.mpr r.primitive⟩
    by_contra! gt
    obtain ⟨T,b,sz⟩ := r.budget (by omega)
    exact next.not_ge (b.cost_le one (by omega) (by omega))
  obtain ⟨T,b,sz⟩ := initial_budget one pos fit
  have r := b.essentialRow (card_pos.mp (by omega))
  exact ⟨T,_,r.toBoundedRow,fun _ sub ok => by rw [r.full sub ok,sz]⟩

/-- Remove an oversized coordinate and cancel the remaining gcd. Every
other deletion now destroys the possibility of a Bézout identity. -/
theorem Critical.essentialRow (c : Critical N h U) (one : 1 < N)
    (many : 4 ≤ U.card) (compat : Compatible N h U) :
    ∃ k ∈ U, ∃ a, EssentialRow N h (U.erase k) a := by
  haveI : Fact (1 < N) := ⟨one⟩
  obtain ⟨x,rep,primitive,⟨k,hk,large⟩,le⟩ := c.primitive one many compat
  let V := U.erase k
  let f := fun i => (x i).natAbs
  let d := V.gcd f
  let a := fun i => f i / d
  have pos (i) (hi : i ∈ V) : 0 < f i :=
    Int.natAbs_pos.mpr fun e => (rep.unit c.unit (mem_erase.mp hi).2).ne_zero
      (by rw [e,Int.cast_zero])
  have dp : 0 < d := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by
      unfold V; rw [card_erase_of_mem hk]; omega)
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi) (pos i hi)
  have scale (i) (hi : i ∈ V) : d * a i = f i :=
    Nat.mul_div_cancel' (Finset.gcd_dvd hi)
  have norm (n : ℕ) : normalize n = n := by simp
  have scale_gcd {W : Finset ℕ} (sub : W ⊆ V) : d * W.gcd a = W.gcd f := by
    have e := gcd_congr (show W = W from rfl) (fun i hi => scale i (sub hi))
    simpa only [Finset.gcd_mul_left,norm] using e
  refine ⟨k,hk,a,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
  · intro i hi
    exact Nat.div_pos (Nat.le_of_dvd (pos i hi) (Finset.gcd_dvd hi)) dp
  · intro i hi
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact le k hk i hi)
  · intro i hi
    have unit := rep.unit c.unit (mem_erase.mp hi).2
    have uf : IsUnit (f i : ZMod N) := by
      rcases Int.natAbs_eq (x i) with e|e
      · rwa [e,Int.cast_natCast] at unit
      · rw [e,Int.cast_neg,Int.cast_natCast] at unit
        simpa only [neg_neg] using unit.neg
    rw [← scale i hi,Nat.cast_mul] at uf
    exact isUnit_of_dvd_unit (dvd_mul_left ..) uf
  · apply Nat.eq_of_mul_eq_mul_left dp
    rw [scale_gcd (Subset.refl V),mul_one]
  intro i hi e
  let D := (U.erase i).gcd f
  have dd : D ∣ d := by
    have eq := scale_gcd (erase_subset i V)
    rw [e,mul_one] at eq
    rw [eq]
    exact Finset.dvd_gcd fun j hj => Finset.gcd_dvd
      (mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_erase.mp (mem_erase.mp hj).2).2⟩)
  have D1 : D = 1 := by
    apply Nat.dvd_one.mp
    rw [← primitive]
    apply Finset.dvd_gcd
    intro j hj
    by_cases eq : j = i
    · subst j
      exact dd.trans (Finset.gcd_dvd hi)
    exact Finset.gcd_dvd (mem_erase.mpr ⟨eq,hj⟩)
  have bound : f k ≤ h * D :=
    le i (mem_erase.mp hi).2 k (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hk⟩)
  rw [D1,mul_one] at bound
  exact large.not_ge bound

theorem Critical.upper_of_compatible (c : Critical N h U) (one : 1 < N)
    (many : 4 ≤ U.card) (compat : Compatible N h U) :
    ∃ T, Budget N h T ∧ T.card + 1 = U.card := by
  obtain ⟨k,hk,a,r⟩ := c.essentialRow one many compat
  obtain ⟨T,b,size⟩ := r.budget (by rw [card_erase_of_mem hk]; omega)
  exact ⟨T,b,by rw [size,card_erase_of_mem hk]; omega⟩

/-- The exact modular and Bézout support parameters differ by one. -/
theorem helly_and_support (one : 1 < N) (big : h ^ 2 < N) (many : 3 ≤ j)
    (fit : cost N j ≤ h) (next : h < cost N (j + 1)) :
    HellyNumber N h (j + 1) ∧ SupportNumber N h j :=
  ⟨exact_formula one big many fit next,support_formula one (by omega) fit next⟩

end HellyNumbers
