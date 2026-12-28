import HellyNumbers.Classification
import HellyNumbers.Formula

/-! # Equality cases of the prime-product bound

Sort the gcds of deletions retaining a largest entry. The i-th such divisor
has at least i distinct eligible primes below it or equal to it (one-based
indexing). Equality in the cost estimate forces every divisor except the
first to equal the matching eligible prime.
-/

namespace HellyNumbers
open Finset
variable {N h j : ℕ} {W : Finset ℕ}

private theorem div_product {V : Finset ℕ} {d : ℕ → ℕ} {b : ℕ}
    (cop : ∀ i ∈ V, ∀ k ∈ V, i ≠ k → (d i).Coprime (d k))
    (dv : ∀ i ∈ V, d i ∣ b) : (∏ i ∈ V, d i) ∣ b := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [prod_insert hi]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.prod_right fun k hk =>
        cop i (mem_insert_self ..) k (mem_insert_of_mem hk) (fun e => hi (e ▸ hk)))
      (dv i (mem_insert_self ..))
      (ih (fun k hk l hl => cop k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
        fun k hk => dv k (mem_insert_of_mem hk))

/-- Rank lower bound for a strictly increasing sequence of coprime, nontrivial
divisors of a unit. -/
private theorem rank_le {d : ℕ → ℕ}
    (ordered : StrictMonoOn d ↑(range j))
    (cop : ∀ i ∈ range j, ∀ k ∈ range j, i ≠ k → (d i).Coprime (d k))
    (gt : ∀ i ∈ range j, 1 < d i)
    (unit : ∀ i ∈ range j, (d i).Coprime N)
    {i : ℕ} (hi : i ∈ range j) : Nat.nth (eligible N) i ≤ d i := by
  classical
  let q := fun k => (d k).minFac
  have sub : range (i+1) ⊆ range j := range_mono (mem_range.mp hi)
  have prime (k) (hk : k ∈ range (i+1)) : Nat.Prime (q k) :=
    Nat.minFac_prime (gt k (sub hk)).ne'
  have inj : Set.InjOn q ↑(range (i+1)) := by
    intro k hk l hl e
    by_contra ne
    have c := cop k (sub hk) l (sub hl) ne
    exact (prime k hk).ne_one
      (Nat.dvd_one.mp (show q k ∣ 1 by
        rw [← c.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.minFac_dvd _) (by rw [e]; exact Nat.minFac_dvd _)))
  apply Nat.le_of_lt_succ
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  apply lt_of_lt_of_le (show i < ((range (i+1)).image q).card by
    rw [card_image_of_injOn inj,card_range]; omega)
  apply card_le_card
  intro y hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  have le : d k ≤ d i := ordered.monotoneOn (sub hk) hi (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have bd := Nat.le_of_dvd (by have := gt k (sub hk); omega : 0 < d k)
    (Nat.minFac_dvd (d k))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bd.trans le)),
    prime k hk,(unit k (sub hk)).of_dvd_left (Nat.minFac_dvd _)⟩

/-- A family can be indexed in strictly increasing order of any injective weight. -/
private theorem order_weights {I : Finset ℕ} {d : ℕ → ℕ}
    (card : I.card = j) (inj : Set.InjOn d ↑I) :
    ∃ w : ℕ → ℕ, Set.InjOn w ↑(range j) ∧ (range j).image w = I ∧
      StrictMonoOn (fun i => d (w i)) ↑(range j) := by
  classical
  let D := I.image d
  let g := Nat.nth (fun a => a ∈ D)
  have fin : (setOf (fun a => a ∈ D)).Finite := D.finite_toSet
  have size : fin.toFinset.card = j := by
    rw [show fin.toFinset = D by ext; simp, show D = I.image d from rfl,
      card_image_of_injOn inj,card]
  have sorted : StrictMonoOn g ↑(range j) :=
    (Nat.nth_strictMonoOn fin).mono fun i hi => by
      change i < fin.toFinset.card
      rw [size]
      exact mem_range.mp hi
  have pick (i) (hi : i ∈ range j) : ∃ k ∈ I, d k = g i :=
    mem_image.mp (show g i ∈ D from Nat.nth_mem_of_lt_card fin (by
      rw [size]; exact mem_range.mp hi))
  choose! w mem eq using pick
  have iw : Set.InjOn w ↑(range j) := by
    intro i hi k hk e
    exact sorted.injOn hi hk (by rw [← eq _ hi,← eq _ hk,e])
  refine ⟨w,iw,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem i hi
  · rw [card_image_of_injOn iw,card,card_range]
  intro i hi k hk lt
  change d (w i) < d (w k)
  rw [eq i hi,eq k hk]
  exact sorted hi hk lt

namespace PrimitiveSet

/-- Label of an entry in a primitive set. -/
def divisor (W : Finset ℕ) (w : ℕ) : ℕ := (W.erase w).gcd id

theorem coprime (p : PrimitiveSet N h W) {a b : ℕ} (ne : a ≠ b) :
    (divisor W a).Coprime (divisor W b) := by
  have c := p.identity.coprime ne
  simp only [Int.natAbs_natCast] at c
  exact c

theorem divisor_dvd {a b : ℕ} (hb : b ∈ W) (ne : b ≠ a) :
    divisor W a ∣ b := Finset.gcd_dvd (mem_erase.mpr ⟨ne,hb⟩)

/-- Complete arithmetic shape of a parameter set at a threshold. With zero-based
indices the exceptional divisor is r and the corresponding entry w 0 equals h. -/
structure Shape (N h j M r : ℕ) (W : Finset ℕ) (w : ℕ → ℕ) : Prop where
  inj : Set.InjOn w ↑(range j)
  entries : (range j).image w = W.erase M
  first : w 0 = h
  maximum : M = r * h
  power : ∃ a : ℕ, 0 < a ∧ r = Nat.nth (eligible N) 0 ^ a
  small : r < Nat.nth (eligible N) 1
  exceptional : divisor W (w 0) = r
  ordinary : ∀ i ∈ (range j).erase 0, divisor W (w i) = Nat.nth (eligible N) i
  coeff : ∀ i ∈ (range j).erase 0, ∃ t : ℕ,
    1 ≤ t ∧ t ≤ Nat.nth (eligible N) i / r ∧ t.Coprime N ∧
    w i = M / Nat.nth (eligible N) i * t

private theorem force_equality (one : 1 < N) (many : 2 ≤ j)
    {M : ℕ} (pos : 0 < M) {d : ℕ → ℕ}
    (cop : ∀ i ∈ range j, ∀ k ∈ range j, i ≠ k → (d i).Coprime (d k))
    (gt : ∀ i ∈ range j, 1 < d i)
    (dv : ∀ i ∈ range j, d i ∣ M)
    (u : M.Coprime N) (ordered : StrictMonoOn d ↑(range j))
    (lim : M ≤ h * d 0) (ht : h = cost N j) :
    M = d 0 * h ∧ (∏ i ∈ range j, d i) = M ∧
    ∀ i ∈ (range j).erase 0, d i = Nat.nth (eligible N) i := by
  have hz : 0 ∈ range j := mem_range.mpr (by omega)
  have bound : (∏ i ∈ range j, d i) ≤ M := Nat.le_of_dvd pos (div_product cop dv)
  have bd : (∏ i ∈ (range j).erase 0, d i) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d 0 from lt_trans Nat.zero_lt_one (gt 0 hz))
    rw [prod_erase_mul _ _ hz]
    exact bound.trans lim
  have lo (i) (hi : i ∈ (range j).erase 0) : Nat.nth (eligible N) i ≤ d i :=
    rank_le ordered cop gt (fun k hk => u.of_dvd_left (dv k hk)) (mem_erase.mp hi).2
  have tight : (∏ i ∈ (range j).erase 0, d i) = h := le_antisymm bd
    (by rw [ht]; exact prod_le_prod (fun _ _ => Nat.zero_le _) lo)
  have prod : (∏ i ∈ range j, d i) = h * d 0 := by
    rw [← prod_erase_mul _ _ hz, tight]
  have eq := le_antisymm lim (prod ▸ bound)
  refine ⟨eq.trans (mul_comm ..),prod.trans eq.symm,?_⟩
  intro i hi
  by_contra ne
  have bad : cost N j < ∏ i ∈ (range j).erase 0, d i :=
    prod_lt_prod (fun k _ => (Nat.nth_mem_of_infinite (infinite_eligible one) k).1.pos)
      lo ⟨i,hi,lt_of_le_of_ne (lo i hi) (Ne.symm ne)⟩
  exact bad.ne (ht.symm.trans tight.symm)

/-- Any eligible prime strictly below the second one is the first. -/
private theorem only_first (one : 1 < N) {q : ℕ} (e : eligible N q)
    (lt : q < Nat.nth (eligible N) 1) : q = Nat.nth (eligible N) 0 := by
  classical
  apply le_antisymm (Nat.le_nth_of_lt_nth_succ lt e)
  rw [← Nat.nth_count e]
  exact Nat.nth_monotone (infinite_eligible one) (Nat.zero_le _)

theorem threshold (p : PrimitiveSet N h W) (one : 1 < N) (many : 2 ≤ j)
    (size : W.card = j + 1) (ht : h = cost N j) {M : ℕ} (hm : M ∈ W)
    (largest : ∀ w ∈ W, w ≤ M) :
    ∃ (r : ℕ) (w : ℕ → ℕ), Shape N h j M r W w := by
  obtain ⟨a,ha,l⟩ := p.large
  have large := lt_of_lt_of_le l (largest a ha)
  have mp : 0 < M := Nat.zero_lt_of_lt large
  have unit : M.Coprime N := (ZMod.isUnit_iff_coprime ..).mp (p.unit M hm)
  have hz : 0 ∈ range j := mem_range.mpr (by omega)
  have ho : 1 ∈ (range j).erase 0 := mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have gt (k) (hk : k ∈ W.erase M) : 1 < divisor W k := by
    have b := p.bound k (mem_erase.mp hk).2 M (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hk).1,hm⟩)
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact large.trans_le b : h * 1 < h * divisor W k)
      (Nat.zero_le _)
  have inj : Set.InjOn (divisor W) ↑(W.erase M) := by
    intro x hx y _ eq
    by_contra ne
    exact (gt x hx).ne' ((p.coprime ne).eq_one_of_dvd (dvd_of_eq eq))
  obtain ⟨w,iw,image,ordered⟩ := order_weights (by rw [card_erase_of_mem hm,size]; omega :
    (W.erase M).card = j) inj
  let d i := divisor W (w i)
  let r := d 0
  have mem (i) (hi : i ∈ range j) : w i ∈ W.erase M := image ▸ mem_image_of_mem w hi
  have wi (i) (hi : i ∈ range j) : w i ∈ W := (mem_erase.mp (mem i hi)).2
  have mn (i) (hi : i ∈ range j) : M ≠ w i := Ne.symm (mem_erase.mp (mem i hi)).1
  have dv (i) (hi : i ∈ range j) : d i ∣ M := divisor_dvd hm (mn i hi)
  have cop (i) (hi : i ∈ range j) (k) (hk : k ∈ range j) (ne : i ≠ k) :
      (d i).Coprime (d k) := p.coprime (fun e => ne (iw hi hk e))
  have limit : M ≤ h * d 0 := p.bound _ (wi 0 hz) _ (mem_erase.mpr ⟨mn 0 hz,hm⟩)
  obtain ⟨eq,prod,ordinary⟩ := force_equality one many mp cop
    (fun i hi => gt _ (mem i hi)) dv unit ordered limit ht
  have small : r < Nat.nth (eligible N) 1 := by
    rw [← ordinary 1 ho]
    exact ordered hz (mem_erase.mp ho).2 (by decide : 0 < 1)
  have rg : 1 < r := gt _ (mem 0 hz)
  have hp : 0 < h := Nat.pos_of_dvd_of_pos (show h ∣ M by rw [eq]; exact dvd_mul_left ..) mp
  have power : ∃ a : ℕ, 0 < a ∧ r = Nat.nth (eligible N) 0 ^ a := by
    have e := Nat.eq_prime_pow_of_unique_prime_dvd (show r ≠ 0 by omega)
      (p := Nat.nth (eligible N) 0) (fun {q} pq dq =>
        only_first one ⟨pq, unit.of_dvd_left (dq.trans (dv 0 hz))⟩
          ((Nat.le_of_dvd (by omega : 0 < r) dq).trans_lt small))
    refine ⟨_,?_,e⟩
    by_contra! fail
    rw [show r.primeFactorsList.length = 0 by omega, pow_zero] at e
    omega
  have oth (i) (hi : i ∈ range j) : (∏ k ∈ (range j).erase i, d k) ∣ w i := by
    apply div_product (fun k hk l hl => cop k (mem_erase.mp hk).2 l (mem_erase.mp hl).2)
    intro k hk
    exact divisor_dvd (wi i hi) (fun e => (mem_erase.mp hk).1
      (iw (mem_erase.mp hk).2 hi e.symm))
  have hw : h ∣ w 0 := by
    have e : (∏ k ∈ (range j).erase 0, d k) = h := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < r)
      change (∏ k ∈ (range j).erase 0, d k) * d 0 = h * d 0
      rw [prod_erase_mul _ _ hz,prod,eq,mul_comm]
    exact e ▸ oth 0 hz
  have wu (i) (hi : i ∈ range j) : (w i).Coprime N :=
    (ZMod.isUnit_iff_coprime ..).mp (p.unit _ (wi i hi))
  have wp (i) (hi : i ∈ range j) : 0 < w i := by
    have c := (wu i hi).gcd_eq_one
    by_contra! fail
    rw [show w i = 0 by omega, Nat.gcd_zero_left] at c
    omega
  have ds : divisor W M = 1 := by
    have c : M.Coprime (divisor W M) := by
      apply Nat.Coprime.of_dvd_left (dvd_of_eq prod.symm)
      exact Nat.Coprime.prod_left (fun i hi => p.coprime (Ne.symm (mn i hi)))
    have hd := c.of_dvd_left (show h ∣ M by rw [eq]; exact dvd_mul_left ..)
    have both := hd.mul_dvd_of_dvd_of_dvd hw (divisor_dvd (wi 0 hz) (mn 0 hz).symm)
    have lt : divisor W M < r := by
      have bd := (Nat.le_of_dvd (wp 0 hz) both).trans_lt
        (lt_of_le_of_ne (largest _ (wi 0 hz)) (mn 0 hz).symm)
      rw [mul_comm] at bd
      exact lt_of_mul_lt_mul_right (bd.trans_eq eq) hp.le
    by_contra ne
    obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd ne
    have qw := dq.trans (divisor_dvd (wi 0 hz) (mn 0 hz).symm)
    have ql := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
      (divisor_dvd (wi 0 hz) (mn 0 hz).symm) (wp 0 hz)) dq
    have qeq := only_first one ⟨pq,(wu 0 hz).of_dvd_left qw⟩
      (ql.trans_lt (lt.trans small))
    have qr : q ∣ r := by
      obtain ⟨b,pb,eb⟩ := power
      rw [eb,qeq]
      exact dvd_pow_self _ pb.ne'
    exact pq.not_dvd_one (by rw [← c.gcd_eq_one]; exact Nat.dvd_gcd (qr.trans (dv 0 hz)) dq)
  have short (i) (hi : i ∈ range j) : w i ≤ h := by
    have b := p.bound M hm (w i) (mem i hi)
    change w i ≤ h * divisor W M at b
    rwa [ds,mul_one] at b
  refine ⟨r,w,iw,image,le_antisymm (short 0 hz) (Nat.le_of_dvd (wp 0 hz) hw),
    eq,power,small,rfl,ordinary,?_⟩
  intro i hi
  have ir := (mem_erase.mp hi).2
  let a := ∏ k ∈ (range j).erase i, d k
  have am : a * d i = M := (prod_erase_mul _ _ ir).trans prod
  have ip : 0 < d i := lt_trans Nat.zero_lt_one (gt _ (mem i ir))
  obtain ⟨t,et⟩ : a ∣ w i := oth i ir
  have td : t ∣ w i := by rw [et]; exact dvd_mul_left ..
  rw [← ordinary i hi]
  refine ⟨t,Nat.pos_of_dvd_of_pos td (wp i ir),?_,(wu i ir).of_dvd_left td,?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      t * r * h = w i * d i := by
        rw [mul_assoc,show r * h = M from eq.symm,← am,et]; ring
      _ ≤ h * d i := Nat.mul_le_mul_right _ (short i ir)
      _ = d i * h := mul_comm ..
  · rw [← am,Nat.mul_div_cancel _ ip,et]

end PrimitiveSet
end HellyNumbers
