import HellyNumbers.Search.Runtime

/-! # Kernel reductions of the radius-15 upper bound -/

namespace HellyNumbers.Search
set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_37 : upper 37 15 10 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_59 : upper 59 15 6 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_79 : upper 79 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_103 : upper 103 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_131 : upper 131 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_157 : upper 157 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_181 : upper 181 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_211 : upper 211 15 4 = true := by decide +kernel

end HellyNumbers.Search
