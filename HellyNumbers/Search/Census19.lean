import HellyNumbers.Search.Four

/-! # Kernel computation for prime 19 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_19 : inverseCheck 19 = true ∧
    census 19 = [52, 13, 3, 0, 0, 4, 6, 0] := by decide +kernel

end HellyNumbers.Search
