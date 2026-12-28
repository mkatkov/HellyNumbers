import HellyNumbers.Search.Witness
import HellyNumbers.Search.Four

/-! # The six printed examples, including the order of deletion witnesses

The search for a full fit uses the complete residue ring. -/

namespace HellyNumbers.Search

def example29 (x y z a b c d k : ℕ) : Bool :=
  certificate 841 28 [1,x,y,z] [a,b,c,d] &&
    passes 841 28 a [x,y,z] && passes 841 28 b [1,y,z] &&
    passes 841 28 c [1,x,z] && passes 841 28 d [1,x,y] &&
    shape (edges 841 x y z a b c d) == k

theorem example29_critical {x y z a b c d k : ℕ} (ok : example29 x y z a b c d k = true) :
    Critical 841 28 [1,x,y,z].toFinset := by
  simp only [example29, Bool.and_eq_true] at ok
  exact certificate_sound (w := [a,b,c,d]) (by decide) ok.1.1.1.1.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Each of the six checks rules out all 841 candidate multipliers.
theorem examples29 :
    example29 2 119 279 410 21 12 14 0 = true ∧
    example29 2 62 93 407 27 9 14 1 = true ∧
    example29 2 61 390 414 28 13 14 2 = true ∧
    example29 2 151 300 412 28 14 11 3 = true ∧
    example29 2 62 124 407 27 7 14 4 = true ∧
    example29 33 161 201 230 21 25 26 5 = true := by decide +kernel

end HellyNumbers.Search
