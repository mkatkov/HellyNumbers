import HellyNumbers.Search.Four
import HellyNumbers.Search.Sound

/-! # Correctness of the anchored enumeration -/

namespace HellyNumbers.Search
open Finset
variable {N h x y z : ℕ}

private theorem sparse_spec (d h a : ℕ) :
    (sparse N d h).testBit a = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ h ∧ i.Coprime N ∧ (d*i % N = a ∨ N - d*i % N = a) := by
  induction h with
  | zero => simp [sparse]
  | succ h ih =>
    rw [sparse,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases u : (h+1).Coprime N
    · rw [if_pos u,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
        decide_eq_true_eq,decide_eq_true_eq]
      constructor
      · rintro (⟨i,b,c,e,f⟩|v)
        · exact ⟨i,b,by omega,e,f⟩
        exact ⟨_,by omega,le_rfl,u,v⟩
      rintro ⟨i,b,c,e,f⟩
      by_cases last : i = h+1
      · subst i; exact Or.inr f
      exact Or.inl ⟨i,b,by omega,e,f⟩
    rw [if_neg u]
    simp only [Nat.zero_testBit,Bool.false_eq_true,or_false]
    exact ⟨fun ⟨i,b,c,e,f⟩ => ⟨i,b,by omega,e,f⟩, fun ⟨i,b,c,e,f⟩ =>
      ⟨i,b,by have : i ≠ h+1 := fun eq => u (eq ▸ e); omega,e,f⟩⟩

private theorem signs [NeZero N] {d i a : ℕ}
    (nz : (d : ZMod N) * i ≠ 0) :
    (d*i % N = a ∨ N - d*i % N = a) ↔ a < N ∧
      ((a : ZMod N) = d * (i : ZMod N) ∨ (a : ZMod N) = -(d * (i : ZMod N))) := by
  let v : ZMod N := d * (i : ZMod N)
  haveI : NeZero v := ⟨nz⟩
  have e : d*i % N = v.val := by rw [← ZMod.val_natCast, Nat.cast_mul]
  rw [e,← ZMod.val_neg_of_ne_zero v]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨v.val_lt,Or.inl (ZMod.natCast_zmod_val _)⟩
    exact ⟨(-v).val_lt,Or.inr (ZMod.natCast_zmod_val _)⟩
  rintro ⟨ha,h1|h1⟩
  · left
    change (a : ZMod N) = v at h1
    rw [← h1,ZMod.val_natCast,Nat.mod_eq_of_lt ha]
  right
  change (a : ZMod N) = -v at h1
  rw [← h1,ZMod.val_natCast,Nat.mod_eq_of_lt ha]

theorem mask_eq (one : 1 < N) (big : 2 * h < N) (x : ℕ) : mask N h x = row N h x := by
  haveI : Fact (1 < N) := ⟨one⟩
  let d := x ^ (h*(h+1)-1) % N
  by_cases e : d*x % N = 1
  · have inv : (d : ZMod N) * (x : ZMod N) = 1 := by
      apply ZMod.val_injective
      rw [← Nat.cast_mul,ZMod.val_natCast,e,ZMod.val_one]
    have ud : IsUnit (d : ZMod N) := ⟨⟨_,_,inv,(mul_comm ..).trans inv⟩,rfl⟩
    have ux : IsUnit (x : ZMod N) := ⟨⟨_,_,(mul_comm ..).trans inv,inv⟩,rfl⟩
    unfold mask
    rw [if_pos (beq_iff_eq.mpr e)]
    apply Nat.eq_of_testBit_eq
    intro a
    apply Bool.eq_iff_iff.mpr
    rw [sparse_spec,row_spec]
    constructor
    · rintro ⟨i,_,le,cop,sgn⟩
      have ui := (ZMod.isUnit_iff_coprime i N).mpr cop
      have unit := ud.mul ui
      obtain ⟨lt,alt⟩ := (signs unit.ne_zero).mp sgn
      have short : (i : ZMod N).valMinAbs.natAbs ≤ h := by
        rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left ..).trans le
      have mul : (d : ZMod N) * i * (x : ZMod N) = i := by
        rw [mul_right_comm,inv,one_mul]
      rcases alt with r|r
      · rw [r,mul]; exact ⟨lt,unit,short⟩
      rw [r,neg_mul,mul,ZMod.natAbs_valMinAbs_neg]
      exact ⟨lt,unit.neg,short⟩
    rintro ⟨ha,ua,short⟩
    let v := (a : ZMod N) * (x : ZMod N)
    let i := v.valMinAbs.natAbs
    have uv : IsUnit v := ua.mul ux
    have pos : 1 ≤ i := Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero _).mp uv.ne_zero)
    have val : (i : ZMod N) = v ∨ (i : ZMod N) = -v := by
      unfold i
      rw [ZMod.natCast_natAbs_valMinAbs]
      split <;> simp
    have ui : IsUnit (i : ZMod N) := val.elim (fun e => e.symm ▸ uv) (fun e => e.symm ▸ uv.neg)
    refine ⟨i,pos,short,(ZMod.isUnit_iff_coprime ..).mp ui,
      (signs (ud.mul ui).ne_zero).mpr ⟨ha,?_⟩⟩
    have eq : (d : ZMod N) * v = a := by unfold v; rw [mul_left_comm,inv,mul_one]
    rcases val with r|r
    · exact Or.inl (by rw [r,eq])
    exact Or.inr (by rw [r,mul_neg,eq,neg_neg])
  unfold mask
  exact if_neg (fun h => e (beq_iff_eq.mp h))


private theorem live_iff [NeZero N] (big : 2 * h < N) (U : Finset ℕ) :
    Fits N h U ↔ ∃ a, a < N ∧ a.Coprime N ∧
      ∀ i ∈ U, min (a * i % N) (N - a * i % N) ≤ h := by
  rw [fits_test big]
  simp only [test,decide_eq_true_eq]
  exact ⟨fun ⟨a,b⟩ => ⟨a,a.isLt,b⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

private theorem nonzero (v : ℕ) : v ≠ 0 ↔ ∃ a, v.testBit a = true := by
  refine ⟨fun h => ⟨_,Nat.testBit_log2 h⟩,?_⟩
  rintro ⟨a,e⟩ rfl
  simp at e

private theorem fit3 (one : 1 < N) (big : 2 * h < N) (i j k : ℕ) :
    Fits N h {i,j,k} ↔ mask N h i &&& mask N h j &&& mask N h k ≠ 0 := by
  haveI : Fact (1 < N) := ⟨one⟩
  rw [live_iff big,nonzero]
  apply exists_congr
  intro a
  simp only [mask_eq one big,row,bits_spec,Nat.testBit_and,Bool.and_eq_true,
    decide_eq_true_eq,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  tauto

private theorem fit4 (one : 1 < N) (big : 2 * h < N) (i j k l : ℕ) :
    Fits N h {i,j,k,l} ↔ mask N h i &&& mask N h j &&& mask N h k &&& mask N h l ≠ 0 := by
  haveI : Fact (1 < N) := ⟨one⟩
  rw [live_iff big,nonzero]
  apply exists_congr
  intro a
  simp only [mask_eq one big,row,bits_spec,Nat.testBit_and,Bool.and_eq_true,
    decide_eq_true_eq,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  tauto

private theorem trim (A X Y Z : ℕ) :
    (compatible A X Y = true ∧ compatible A X Z = true ∧
      A &&& Y &&& Z ≠ 0 ∧ A &&& X &&& Y &&& Z = 0 ∧ X &&& Y &&& Z ≠ 0) ↔
    (A &&& X &&& Y ≠ 0 ∧ A &&& X &&& Z ≠ 0 ∧
      A &&& Y &&& Z ≠ 0 ∧ A &&& X &&& Y &&& Z = 0 ∧ X &&& Y &&& Z ≠ 0) := by
  simp only [compatible,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨a,_⟩,_⟩,⟨⟨b,_⟩,_⟩,rest⟩
    exact ⟨a,b,rest⟩
  rintro ⟨a,b,c,d,e⟩
  have f := d
  rw [Nat.and_right_comm _ Y Z] at f
  refine ⟨⟨⟨a,fun eq => b (by rw [← eq]; exact d)⟩,
    fun eq => c (by rw [← eq]; exact d)⟩,
    ⟨⟨b,fun eq => a (by rw [← eq]; exact f)⟩,?_⟩,c,d,e⟩
  intro eq
  rw [eq,Nat.and_right_comm] at f
  exact c f

theorem mem_triples (one : 1 < N) (big : 2 * h < N) (x y z : ℕ) :
    (x,y,z) ∈ triples N h ↔ 1 < x ∧ x < y ∧ y < z ∧ z ≤ N / 2 ∧
      Critical N h {1,x,y,z} := by
  have basic : (x,y,z) ∈ triples N h ↔
      (1 < x ∧ x < y ∧ y < z ∧ z ≤ N / 2 ∧ x.Coprime N ∧ y.Coprime N ∧ z.Coprime N) ∧
      (compatible (mask N h 1) (mask N h x) (mask N h y) = true ∧
        compatible (mask N h 1) (mask N h x) (mask N h z) = true ∧
        mask N h 1 &&& mask N h y &&& mask N h z ≠ 0 ∧
        mask N h 1 &&& mask N h x &&& mask N h y &&& mask N h z = 0 ∧
        mask N h x &&& mask N h y &&& mask N h z ≠ 0) := by
    simp [triples,choices,List.mem_flatMap,List.mem_map,and_assoc]
    grind
  rw [basic,trim,← fit3 one big,← fit3 one big,← fit3 one big,← fit3 one big,
    ← not_ne_iff,← fit4 one big]
  by_cases order : 1 < x ∧ x < y ∧ y < z ∧ z ≤ N / 2
  · obtain ⟨ox,oy,oz,sz⟩ := order
    have drop : (∀ i ∈ ({1,x,y,z} : Finset ℕ), Fits N h ({1,x,y,z} \ {i})) ↔
        Fits N h {x,y,z} ∧ Fits N h {1,y,z} ∧ Fits N h {1,x,z} ∧ Fits N h {1,x,y} := by
      simp only [sdiff_singleton_eq_erase,forall_mem_insert,Finset.mem_singleton,forall_eq]
      have a : ({1,x,y,z} : Finset ℕ).erase 1 = {x,y,z} := by ext; simp; omega
      have b : ({1,x,y,z} : Finset ℕ).erase x = {1,y,z} := by ext; simp; omega
      have c : ({1,x,y,z} : Finset ℕ).erase y = {1,x,z} := by ext; simp; omega
      have d : ({1,x,y,z} : Finset ℕ).erase z = {1,x,y} := by ext; simp; omega
      rw [a,b,c,d]
    simp only [sdiff_singleton_eq_erase] at drop
    have unit : (∀ i ∈ ({1,x,y,z} : Finset ℕ), IsUnit (i : ZMod N)) ↔
        x.Coprime N ∧ y.Coprime N ∧ z.Coprime N := by simp [ZMod.isUnit_iff_coprime]
    constructor
    · rintro ⟨⟨_,_,_,_,us⟩,a,b,c,d,e⟩
      exact ⟨ox,oy,oz,sz,unit.mpr us,d,drop.mpr ⟨e,c,b,a⟩⟩
    rintro ⟨_,_,_,_,c⟩
    obtain ⟨e,f,g,l⟩ := drop.mp c.drop
    exact ⟨⟨ox,oy,oz,sz,unit.mp c.unit⟩,l,g,f,c.bad,e⟩
  tauto

theorem triples_nodup (N h : ℕ) : (triples N h).Nodup := by
  have d : (choices N).Nodup := List.nodup_range.filter _
  unfold triples
  dsimp only
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    apply List.nodup_flatMap.mpr
    constructor
    · intro y _
      exact ((d.filter _).filter _).map (fun _ _ eq => (Prod.mk.inj (Prod.mk.inj eq).2).2)
    apply (d.filter _).pairwise_of_forall_ne
    intro i _ j _ ne
    apply List.disjoint_left.mpr
    simp [List.mem_map]
    grind
  apply d.pairwise_of_forall_ne
  intro i _ j _ ne
  apply List.disjoint_left.mpr
  simp [List.mem_flatMap,List.mem_map]
  grind

end HellyNumbers.Search
