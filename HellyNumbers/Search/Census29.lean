import HellyNumbers.Search.Four

/-! # Kernel computation for prime 29 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_29 : inverseCheck 29 = true ∧
    census 29 = [372, 94, 20, 35, 5, 6, 27, 1] := by decide +kernel

end HellyNumbers.Search
