import HellyNumbers.Primitive
import HellyNumbers.Compatible

/-! # Classification of compatible obstructions by unordered integer sets -/

namespace HellyNumbers
open Finset

variable {N h : ℕ} {U W : Finset ℕ} {x : ℕ → ℤ}

/-- Positive primitive parameters. A nonzero unit condition enforces positivity
once the modulus is greater than one. -/
structure PrimitiveSet (N h : ℕ) (W : Finset ℕ) : Prop where
  unit : ∀ w ∈ W, IsUnit (w : ZMod N)
  prim : W.gcd id = 1
  large : ∃ w ∈ W, h < w
  bound : ∀ k ∈ W, ∀ w ∈ W.erase k, w ≤ h * (W.erase k).gcd id

/-- After a common unit scaling and individual sign changes, the members of
U reduce to the distinct labels of W in some order. The witness x records
signed integer lifts of the scaled indices. -/
def SignedReindex (N : ℕ) (U W : Finset ℕ) : Prop :=
  ∃ x : ℕ → ℤ, Represents N U x ∧ Set.InjOn (fun i => (x i).natAbs) ↑U ∧
    U.image (fun i => (x i).natAbs) = W

theorem SignedReindex.card_eq (e : SignedReindex N U W) : W.card = U.card := by
  obtain ⟨_,_,inj,rfl⟩ := e
  exact card_image_of_injOn inj

private theorem image_erase_at {f : ℕ → ℕ} (inj : Set.InjOn f ↑U)
    {k : ℕ} (hk : k ∈ U) : (U.image f).erase (f k) = (U.erase k).image f := by
  ext w
  constructor
  · intro hw
    obtain ⟨ne,mem⟩ := mem_erase.mp hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun e => ne (congrArg f e),hi⟩,rfl⟩
  intro hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact mem_erase.mpr ⟨fun e => ne (inj mem hk e), mem_image_of_mem f mem⟩

theorem PrimitiveLift.inj (p : PrimitiveLift N h U x) :
    Set.InjOn (fun i => (x i).natAbs) ↑U := by
  intro i hi j hj eq
  by_contra ne
  apply p.distinct i hi j hj ne
  rwa [Int.abs_eq_natAbs,Int.abs_eq_natAbs,Nat.cast_inj]

theorem PrimitiveLift.parameters (p : PrimitiveLift N h U x) :
    PrimitiveSet N h (U.image (fun i => (x i).natAbs)) := by
  let f := fun i => (x i).natAbs
  refine ⟨?_, by rw [gcd_image]; exact p.prim, ?_, ?_⟩
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have u := p.rep.unit p.unit hi
    rcases Int.natAbs_eq_iff.mp (rfl : (x i).natAbs = f i) with e|e
    · rw [e,Int.cast_natCast] at u
      exact u
    rw [e,Int.cast_neg,Int.cast_natCast] at u
    simpa using u.neg
  · obtain ⟨i,hi,l⟩ := p.large
    exact ⟨_,mem_image_of_mem f hi,l⟩
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rw [image_erase_at p.inj hi, gcd_image]
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact p.bound i hi j hj

theorem PrimitiveSet.lift (p : PrimitiveSet N h W) (e : SignedReindex N U W) :
    ∃ x : ℕ → ℤ, PrimitiveLift N h U x ∧ U.image (fun i => (x i).natAbs) = W := by
  obtain ⟨x,rep,inj,rfl⟩ := e
  let f := fun i => (x i).natAbs
  refine ⟨x,⟨?_,rep,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    obtain ⟨a,_,ha⟩ := rep
    have u : IsUnit (f i : ZMod N) := p.unit _ (mem_image_of_mem f hi)
    have ux : IsUnit (x i : ZMod N) := by
      rcases Int.natAbs_eq_iff.mp (rfl : (x i).natAbs = f i) with e|e
      · rw [e,Int.cast_natCast]; exact u
      rw [e,Int.cast_neg,Int.cast_natCast]
      exact u.neg
    rw [ha i hi] at ux
    exact isUnit_of_dvd_unit (dvd_mul_left ..) ux
  · have g := p.prim
    rw [gcd_image] at g
    exact g
  · obtain ⟨w,hw,l⟩ := p.large
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact ⟨i,hi,l⟩
  · intro k hk j hj
    have b := p.bound _ (mem_image_of_mem f hk)
    rw [image_erase_at inj hk,gcd_image] at b
    exact b _ (mem_image_of_mem f hj)
  intro i hi j hj ne eq
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs,Nat.cast_inj] at eq
  exact ne (inj hi hj eq)

theorem PrimitiveLift.compatible (p : PrimitiveLift N h U x)
    (one : 1 < N) (many : 4 ≤ U.card) : Compatible N h U := by
  choose! d w nz r b e using p.scalable one many
  refine ⟨w,r,b,?_⟩
  intro k hk l hl i ik il j jk jl
  apply mul_left_cancel₀ (mul_ne_zero (nz k hk) (nz l hl))
  calc
    _ = (d k * w k i) * (d l * w l j) := by ring
    _ = (d l * w l i) * (d k * w k j) := by
      rw [← e k hk i ik,← e l hl j jl,← e l hl i il,← e k hk j jk]
    _ = _ := by ring

/-- Each compatible obstruction has exactly one positive parameter set.
Conversely any signed scaling of a parameter set is a compatible obstruction. -/
theorem classification (one : 1 < N) (big : h ^ 2 < N) (many : 4 ≤ U.card) :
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
    exact image_congr fun _ hi => v.unique p one many big hi
  rintro ⟨W,⟨q,e⟩,_⟩
  obtain ⟨x,p,_⟩ := q.lift e
  exact ⟨p.critical one many big,p.compatible one many⟩

theorem classification_of_five (one : 1 < N) (big : h ^ 2 < N) (many : 5 ≤ U.card) :
    Critical N h U ↔ ∃! W, PrimitiveSet N h W ∧ SignedReindex N U W := by
  rw [← classification one big (by omega)]
  exact ⟨fun c => ⟨c,c.compatible big one many⟩, And.left⟩

theorem PrimitiveSet.identity (p : PrimitiveSet N h W) :
    PrimitiveLift N h W (fun i => (i : ℤ)) := by
  refine ⟨p.unit,⟨1,isUnit_one,by simp⟩,?_,?_,?_,?_⟩
  · simp only [Int.natAbs_natCast]; exact p.prim
  · simpa using p.large
  · simp only [Int.natAbs_natCast]; exact p.bound
  intro i _ j _ ne
  simpa using ne

theorem PrimitiveSet.realize (p : PrimitiveSet N h W)
    (one : 1 < N) (big : h ^ 2 < N) (many : 4 ≤ W.card) :
    Critical N h W ∧ Compatible N h W ∧ ∀ w ∈ W, w ≤ h ^ 2 := by
  refine ⟨p.identity.critical one many big,p.identity.compatible one many,?_⟩
  intro w hw
  simpa using p.identity.le_sq one many hw

end HellyNumbers
