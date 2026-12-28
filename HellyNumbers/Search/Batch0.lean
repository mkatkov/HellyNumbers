import HellyNumbers.Search.Runtime

/-! # Kernel reductions of the radius-15 upper bound -/

namespace HellyNumbers.Search
set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_31 : upper 31 15 0 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_53 : upper 53 15 6 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_73 : upper 73 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_101 : upper 101 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_127 : upper 127 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_151 : upper 151 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_179 : upper 179 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_199 : upper 199 15 4 = true := by decide +kernel

end HellyNumbers.Search
