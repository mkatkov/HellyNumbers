import HellyNumbers.Search.Runtime

/-! # Kernel reductions of the radius-15 upper bound -/

namespace HellyNumbers.Search
set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_43 : upper 43 15 8 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_67 : upper 67 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_89 : upper 89 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_109 : upper 109 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_139 : upper 139 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_167 : upper 167 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_193 : upper 193 15 4 = true := by decide +kernel

end HellyNumbers.Search
