import HellyNumbers.PrivateProduct
import HellyNumbers.PrivateMinor
import HellyNumbers.CubeProduct
import HellyNumbers.Cubic
import HellyNumbers.Count

/-! # Classification using divisibility at the largest coordinate

For a primitive lift, compare a scalable vector with the largest entry on
a deletion retaining both indices. The determinant is divisible by a product
of private factors as well as by the modulus. This works even before the
lift is known to be critical.
-/

namespace HellyNumbers
open Finset ThresholdChoice
variable {N h j : ℕ} {U : Finset ℕ} {x y : ℕ → ℤ}

namespace PrimitiveLift

theorem proportional_wide (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    (big : 2 * h ^ 2 ≤ N * firstProduct (U.card - 3)) (v : Scalable N h U y) :
    ∀ i ∈ U, ∀ j ∈ U, x i * y j = y i * x j := by
  obtain ⟨s,hs,mx⟩ := exists_max_image U (fun l => (x l).natAbs) (card_pos.mp (by omega))
  have ratio (i) (hi : i ∈ U) : x s * y i = x i * y s := by
    by_cases ne : i = s
    · rw [ne]
    obtain ⟨Q,_,ds,di,size⟩ := p.privateProduct one many hs mx hi ne
    obtain ⟨k,hk,avoid⟩ := exists_mem_notMem_of_card_lt_card
      (show ({s,i} : Finset ℕ).card < U.card from lt_of_le_of_lt card_le_two (by omega))
    simp only [mem_insert,mem_singleton,not_or] at avoid
    have sk := mem_erase.mpr ⟨Ne.symm avoid.1,hs⟩
    have ik := mem_erase.mpr ⟨Ne.symm avoid.2,hi⟩
    obtain ⟨d,w,_,rep,b,e⟩ := v k hk
    have eq := privateMinor (p.rep.restrict (erase_subset ..)) rep b sk ik
      (lt_of_le_of_ne (mx i hi) (fun eq => ne (p.inj hi hs eq)))
      (p.rep.unit p.unit hs) ds di size big
    rw [e _ ik,e _ sk]
    linear_combination d * eq
  intro i hi l hl
  apply mul_left_cancel₀ (p.nonzero one hs)
  linear_combination x i * ratio l hl - x l * ratio i hi

theorem unique_wide (p : PrimitiveLift N h U x) (q : PrimitiveLift N h U y)
    (one : 1 < N) (many : 4 ≤ U.card) (big : 2 * h ^ 2 ≤ N * firstProduct (U.card - 3))
    {i : ℕ} (hi : i ∈ U) :
    (x i).natAbs = (y i).natAbs := by
  have eq := p.abs_eq_gcd_mul (p.proportional_wide one many big (q.scalable one many)) hi
  rw [q.prim, mul_one] at eq
  exact eq.symm

theorem critical_wide (p : PrimitiveLift N h U x) (one : 1 < N) (many : 4 ≤ U.card)
    (big : 2 * h ^ 2 ≤ N * firstProduct (U.card - 3)) : Critical N h U := by
  refine ⟨p.unit, ?_, ?_⟩
  · rintro ⟨y,r,b⟩
    have s : Scalable N h U y := by
      intro k _
      exact ⟨1,y,one_ne_zero,r.restrict (erase_subset ..),
        fun i hi => b i (mem_erase.mp hi).2, fun i _ => (one_mul _).symm⟩
    obtain ⟨i,hi,l⟩ := p.large
    haveI : Fact (1 < N) := ⟨one⟩
    have nz : y i ≠ 0 := fun e => (r.unit p.unit hi).ne_zero (by rw [e,Int.cast_zero])
    have pos : 0 < U.gcd (fun t => (y t).natAbs) :=
      Nat.pos_of_dvd_of_pos (gcd_dvd hi) (Int.natAbs_pos.mpr nz)
    have eq := p.abs_eq_gcd_mul (p.proportional_wide one many big s) hi
    exact l.not_ge ((Nat.le_mul_of_pos_right _ pos).trans (eq.symm.le.trans (b i hi)))
  intro k hk
  obtain ⟨_,w,_,r,b,_⟩ := p.scalable one many k hk
  exact ⟨w,r,b⟩

end PrimitiveLift
theorem classification_wide (one : 1 < N) (big : 2 * h ^ 2 ≤ N * firstProduct (U.card - 3))
    (many : 4 ≤ U.card) :
    Critical N h U ∧ Compatible N h U ↔
    ∃! W, PrimitiveSet N h W ∧ SignedReindex N U W := by
  constructor
  · rintro ⟨c,compat⟩
    obtain ⟨x,r,g,l,b⟩ := c.primitive one many compat
    have p : PrimitiveLift N h U x :=
      ⟨c.unit,r,g,l,b, fun _ hi _ hj ne => c.distinct hi hj ne r hi hj⟩
    refine ⟨_,⟨p.parameters,x,r,p.inj,rfl⟩,?_⟩
    rintro W ⟨q,e⟩
    obtain ⟨y,v,rfl⟩ := q.lift e
    exact image_congr fun _ hi => v.unique_wide p one many big hi
  rintro ⟨W,⟨q,e⟩,_⟩
  obtain ⟨x,p,_⟩ := q.lift e
  exact ⟨p.critical_wide one many big,p.compatible one many⟩

theorem classification_cubic (one : 1 < N) (many : 3 ≤ j) (size : U.card = j + 1)
    (big : 32 * h ^ 2 < j ^ 3 * N) :
    Critical N h U ∧ Compatible N h U ↔
      ∃! W, PrimitiveSet N h W ∧ SignedReindex N U W := by
  refine classification_wide (U := U) one ?_ (by omega)
  rw [size, show j + 1 - 3 = j - 2 by omega]
  have bound := Nat.mul_le_mul_right N (cube_product many)
  nlinarith

theorem classification_all_cubic (one : 1 < N) (many : 4 ≤ j) (size : U.card = j + 1)
    (fit : cost N j ≤ h) (big : 32 * h ^ 2 < (j - 1) ^ 3 * N) :
    Critical N h U ↔ ∃! W, PrimitiveSet N h W ∧ SignedReindex N U W := by
  have b := big.trans_le (Nat.mul_le_mul_right N (Nat.pow_le_pow_left (Nat.sub_le j 1) 3))
  rw [← classification_cubic one (by omega) size b]
  exact ⟨fun c => ⟨c,c.compatible_cubic one (by omega) (by omega)
    (Cubic.regime one (by omega) fit b).2.2 big⟩, And.left⟩

theorem threshold_classification_cubic {U : Finset ℕ} (one : 1 < N) (big : 32 * h ^ 2 < j ^ 3 * N)
    (many : 3 ≤ j) (ht : h = cost N j) (size : U.card = j + 1) :
    Critical N h U ∧ Compatible N h U ↔
      ∃! W, W ∈ representatives N h j ∧ SignedReindex N U W := by
  rw [classification_cubic one many size big]
  apply existsUnique_congr
  intro W
  rw [mem_representatives one (by omega) ht]
  exact ⟨fun ⟨p,e⟩ => ⟨⟨p,e.card_eq.trans size⟩,e⟩,fun ⟨⟨p,_⟩,e⟩ => ⟨p,e⟩⟩


/-- Two fits on the same deletion have vanishing minors throughout the cubic range. -/
theorem Critical.deletion_cubic (c : Critical N h U) (one : 1 < N)
    (many : 3 ≤ j) (size : U.card = j + 1) (fit : cost N j ≤ h)
    (big : 32 * h ^ 2 < j ^ 3 * N) {k : ℕ} (hk : k ∈ U)
    (a : Represents N (U.erase k) x) (b : Represents N (U.erase k) y)
    (sx : Small h (U.erase k) x) (sy : Small h (U.erase k) y)
    {i l : ℕ} (hi : i ∈ U.erase k) (hl : l ∈ U.erase k) :
    x i * y l = x l * y i := by
  have card : (U.erase k).card = j := by rw [card_erase_of_mem hk, size]; omega
  by_contra ne
  have le := c.overlap_bound one (erase_subset ..) a b sx sy
    (Cubic.regime one many fit big).2.2 (by omega) hi hl ne
  rw [card] at le
  exact big.not_ge le

end HellyNumbers
