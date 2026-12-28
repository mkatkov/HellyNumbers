import HellyNumbers.Search.Four

/-! # Kernel computation for prime 23 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_23 : inverseCheck 23 = true ∧
    census 23 = [104, 26, 10, 8, 1, 3, 4, 0] := by decide +kernel

end HellyNumbers.Search
