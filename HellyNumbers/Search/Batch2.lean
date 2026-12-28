import HellyNumbers.Search.Runtime

/-! # Kernel reductions of the radius-15 upper bound -/

namespace HellyNumbers.Search
set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_41 : upper 41 15 8 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_61 : upper 61 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_83 : upper 83 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_107 : upper 107 15 5 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_137 : upper 137 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_163 : upper 163 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_191 : upper 191 15 4 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
-- Reduce the exhaustive inclusion and exclusion search in the kernel.
theorem bound_223 : upper 223 15 4 = true := by decide +kernel

end HellyNumbers.Search
