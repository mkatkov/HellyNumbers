import HellyNumbers.Search.Four

/-! # Kernel computation for prime 7 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_7 : inverseCheck 7 = true ∧
    census 7 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

end HellyNumbers.Search
