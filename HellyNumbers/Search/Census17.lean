import HellyNumbers.Search.Four

/-! # Kernel computation for prime 17 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_17 : inverseCheck 17 = true ∧
    census 17 = [41, 12, 2, 6, 1, 0, 2, 1] := by decide +kernel

end HellyNumbers.Search
