import HellyNumbers.Search.Four

/-! # Kernel computation for prime 11 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_11 : inverseCheck 11 = true ∧
    census 11 = [12, 3, 0, 2, 0, 0, 1, 0] := by decide +kernel

end HellyNumbers.Search
