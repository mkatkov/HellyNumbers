import HellyNumbers.Search.Four

/-! # Kernel computation for prime 31 -/

namespace HellyNumbers.Search

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the whole anchored list and all four anchor choices in the kernel.
theorem census_31 : inverseCheck 31 = true ∧
    census 31 = [388, 97, 20, 30, 1, 1, 45, 0] := by decide +kernel

end HellyNumbers.Search
