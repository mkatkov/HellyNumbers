import HellyNumbers.Chain
import HellyNumbers.Exposed
import HellyNumbers.SmallVertex
import HellyNumbers.Support

/-! # The exact Helly formula in the cubic range -/

namespace HellyNumbers
open Finset Overlap
variable {N h j : ℕ} {U S : Finset ℕ} {x y : ℕ → ℤ}

theorem Critical.overlap_bound (c : Critical N h U) (one : 1 < N)
    (sub : S ⊆ U) (a : Represents N S x) (b : Represents N S y)
    (sx : Small h S x) (sy : Small h S y) (big : 6 * h ^ 3 < N ^ 2)
    (many : 3 ≤ S.card) {i k : ℕ} (hi : i ∈ S) (hk : k ∈ S)
    (ind : x i * y k ≠ x k * y i) : S.card ^ 3 * N ≤ 32 * h ^ 2 := by
  haveI : Fact (1 < N) := ⟨one⟩
  have nz (l) (hl : l ∈ S) : x l ≠ 0 := by
    have v := a.unit (fun t ht => c.unit t (sub ht)) hl
    exact fun e => v.ne_zero (by rw [e,Int.cast_zero])
  obtain ⟨V,vs,vc,enc,exp⟩ := select_vertices hi hk ind nz
  have xv : Small h V x := fun l hl => sx l (vs hl)
  have yv : Small h V y := fun l hl => sy l (vs hl)
  have pair : ∀ l ∈ V, ∀ m ∈ V, l ≠ m → x l * y m ≠ x m * y l :=
    fun _ hl _ hm ne => exposed_independent (fun _ h => nz _ (vs h)) exp hl hm ne
  obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp vc
  have index := vertex_index c sub a b sx sy big vs hl hm (pair l hl m hm ne)
    (fun t ht => enc t (mem_sdiff.mp ht).1)
  rw [card_sdiff_of_subset vs] at index
  obtain ⟨p,mem,box,close,inc,dec⟩ := upper_chain vc exp
    (fun _ ht _ hu diff => c.distinct (sub (vs ht)) (sub (vs hu)) diff a (vs ht) (vs hu)) xv yv
  exact Cubic.combine many vc (card_le_card vs) index
    (chain_polygon p vc mem box close inc dec) (covol_two xv yv pair) (covol_three xv yv pair)

theorem Critical.compatible_cubic (c : Critical N h U) (one : 1 < N)
    (many : 3 ≤ j) (size : j + 2 ≤ U.card) (big : 6 * h ^ 3 < N ^ 2)
    (rangeBound : 32 * h ^ 2 < j ^ 3 * N) : Compatible N h U := by
  choose! x rep small using fun k hk => c.drop k hk
  refine ⟨x,rep,small,?_⟩
  intro k hk l hl i ik il t tk tl
  let S := (U.erase k).erase l
  have sk : S ⊆ U.erase k := erase_subset ..
  have sl : S ⊆ U.erase l := fun u hu =>
    mem_erase.mpr ⟨(mem_erase.mp hu).1,(mem_erase.mp (sk hu)).2⟩
  have sz : j ≤ S.card := by
    unfold S
    by_cases e : l ∈ U.erase k
    · rw [card_erase_of_mem e,card_erase_of_mem hk]; omega
    rw [erase_eq_of_notMem e,card_erase_of_mem hk]; omega
  rw [mul_comm (x l i)]
  by_contra ind
  exact rangeBound.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sz 3)).trans
    (c.overlap_bound one (sk.trans (erase_subset ..)) ((rep k hk).restrict sk)
      ((rep l hl).restrict sl) (fun _ ht => small k hk _ (sk ht))
      (fun _ ht => small l hl _ (sl ht)) big (many.trans sz)
      (mem_erase.mpr ⟨(mem_erase.mp il).1,ik⟩)
      (mem_erase.mpr ⟨(mem_erase.mp tl).1,tk⟩) ind))

theorem cubic_formula (one : 1 < N) (many : 3 ≤ j)
    (fit : cost N j ≤ h) (next : h < cost N (j + 1))
    (big : 32 * h ^ 2 < j ^ 3 * N) : HellyNumber N h (j + 1) := by
  obtain ⟨wide,twice,minors⟩ := Cubic.regime one many fit big
  constructor
  · intro U c
    by_contra! gt
    have comp := c.compatible_cubic one many (by omega) minors big
    obtain ⟨T,b,size⟩ := c.upper_of_compatible one (by omega) comp
    exact next.not_ge (b.cost_le one (by omega) (by omega))
  obtain ⟨T,b,size⟩ := initial_budget one (by omega) fit
  obtain ⟨U,c,hu⟩ := b.lower_wide (by rw [size]; exact wide) twice one (by omega)
  exact ⟨U,c,by omega⟩

end HellyNumbers
