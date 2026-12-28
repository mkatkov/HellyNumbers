import HellyNumbers.Search.Runtime

/-! # Kernel reductions of the radius-15 upper bound -/

namespace HellyNumbers.Search
set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_47 : upper 47 15 8 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_71 : upper 71 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_97 : upper 97 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_113 : upper 113 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_149 : upper 149 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_173 : upper 173 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_197 : upper 197 15 4 = true := by decide +kernel

end HellyNumbers.Search
