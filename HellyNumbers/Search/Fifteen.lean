import HellyNumbers.Search.Witness
import HellyNumbers.Search.Sound
import HellyNumbers.Primorial
import HellyNumbers.Search.Batch0
import HellyNumbers.Search.Batch1
import HellyNumbers.Search.Batch2
import HellyNumbers.Search.Batch3
import HellyNumbers.Search.Batch4

/-! # The full-unit boundary at radius fifteen

The outlier search certifies upper bounds. Lower bounds use concrete
families checked by a separate decision procedure. The library defines
HellyNumber using an attaining critical family, so we state the empty
case at 31 as the absence of critical families.
-/

namespace HellyNumbers.Search
open Finset

theorem none_31 (U : Finset ℕ) : ¬ Critical 31 15 U := by
  intro c
  have le := upper_sound (by decide) (by decide) (by decide) bound_31 c
  have eq : U = ∅ := card_eq_zero.mp (by omega)
  exact c.bad ⟨fun _ => 0,⟨1,isUnit_one,by simp [eq]⟩,by simp [Small,eq]⟩

theorem exact_37 : HellyNumber 37 15 10 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_37
    (certificate_sound (u := [1, 2, 6, 8, 9, 10, 11, 12, 14, 17])
      (w := [18, 8, 3, 7, 6, 13, 5, 11, 4, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_41 : HellyNumber 41 15 8 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_41
    (certificate_sound (u := [1, 2, 3, 5, 6, 9, 13, 18]) (w := [18, 9, 6, 13, 3, 2, 14, 15])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_43 : HellyNumber 43 15 8 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_43
    (certificate_sound (u := [1, 2, 3, 4, 6, 12, 14, 18]) (w := [19, 12, 7, 15, 3, 2, 14, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_47 : HellyNumber 47 15 8 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_47
    (certificate_sound (u := [1, 3, 4, 7, 11, 16, 17, 19]) (w := [20, 8, 5, 3, 2, 13, 12, 14])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_53 : HellyNumber 53 15 6 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_53
    (certificate_sound (u := [1, 2, 3, 7, 8, 20]) (w := [21, 14, 6, 5, 2, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_59 : HellyNumber 59 15 6 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_59
    (certificate_sound (u := [1, 2, 3, 7, 15, 24]) (w := [24, 15, 7, 3, 2, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_61 : HellyNumber 61 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_61
    (certificate_sound (u := [1, 2, 4, 8, 16]) (w := [30, 15, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_67 : HellyNumber 67 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_67
    (certificate_sound (u := [1, 2, 4, 8, 18]) (w := [33, 15, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_71 : HellyNumber 71 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_71
    (certificate_sound (u := [1, 2, 4, 9, 19]) (w := [33, 15, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_73 : HellyNumber 73 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_73
    (certificate_sound (u := [1, 2, 4, 9, 20]) (w := [33, 15, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_79 : HellyNumber 79 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_79
    (certificate_sound (u := [1, 2, 5, 10, 22]) (w := [33, 15, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_83 : HellyNumber 83 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_83
    (certificate_sound (u := [1, 2, 5, 12, 24]) (w := [35, 14, 7, 3, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_89 : HellyNumber 89 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_89
    (certificate_sound (u := [1, 2, 6, 13, 38]) (w := [42, 14, 7, 2, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_97 : HellyNumber 97 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_97
    (certificate_sound (u := [1, 2, 14, 26, 47]) (w := [41, 8, 4, 6, 7])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_101 : HellyNumber 101 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_101
    (certificate_sound (u := [1, 2, 15, 30, 32]) (w := [47, 13, 3, 6, 7])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_103 : HellyNumber 103 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_103
    (certificate_sound (u := [1, 2, 6, 20]) (w := [51, 15, 5, 2])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_107 : HellyNumber 107 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_107
    (certificate_sound (u := [1, 2, 16, 32, 34]) (w := [47, 13, 3, 6, 7])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_109 : HellyNumber 109 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_109
    (certificate_sound (u := [1, 2, 17, 19, 45]) (w := [51, 12, 5, 7, 6])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_113 : HellyNumber 113 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_113
    (certificate_sound (u := [1, 2, 7, 16]) (w := [50, 15, 7, 2])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_127 : HellyNumber 127 15 5 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_127
    (certificate_sound (u := [1, 2, 19, 38, 40]) (w := [60, 13, 3, 6, 7])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_131 : HellyNumber 131 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_131
    (certificate_sound (u := [1, 2, 8, 18]) (w := [65, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_137 : HellyNumber 137 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_137
    (certificate_sound (u := [1, 2, 9, 18]) (w := [61, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_139 : HellyNumber 139 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_139
    (certificate_sound (u := [1, 2, 9, 18]) (w := [62, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_149 : HellyNumber 149 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_149
    (certificate_sound (u := [1, 2, 9, 20]) (w := [67, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_151 : HellyNumber 151 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_151
    (certificate_sound (u := [1, 2, 10, 20]) (w := [75, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_157 : HellyNumber 157 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_157
    (certificate_sound (u := [1, 2, 10, 53]) (w := [77, 15, 6, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_163 : HellyNumber 163 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_163
    (certificate_sound (u := [1, 2, 10, 22]) (w := [81, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_167 : HellyNumber 167 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_167
    (certificate_sound (u := [1, 2, 11, 22]) (w := [76, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_173 : HellyNumber 173 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_173
    (certificate_sound (u := [1, 2, 11, 24]) (w := [79, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_179 : HellyNumber 179 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_179
    (certificate_sound (u := [1, 2, 11, 24]) (w := [82, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_181 : HellyNumber 181 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_181
    (certificate_sound (u := [1, 2, 12, 24]) (w := [90, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_191 : HellyNumber 191 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_191
    (certificate_sound (u := [1, 2, 12, 26]) (w := [95, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_193 : HellyNumber 193 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_193
    (certificate_sound (u := [1, 2, 12, 26]) (w := [96, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_197 : HellyNumber 197 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_197
    (certificate_sound (u := [1, 2, 13, 26]) (w := [91, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_199 : HellyNumber 199 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_199
    (certificate_sound (u := [1, 2, 13, 39]) (w := [92, 15, 5, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_211 : HellyNumber 211 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_211
    (certificate_sound (u := [1, 2, 14, 28]) (w := [105, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

theorem exact_223 : HellyNumber 223 15 4 := by
  apply exact_of_search (by decide) (by decide) (by decide) bound_223
    (certificate_sound (u := [1, 2, 14, 30]) (w := [111, 15, 7, 1])
      (by decide) (by decide +kernel))
  decide +kernel

def value15 (N : ℕ) : ℕ :=
  if N = 37 then 10 else if N ≤ 47 then 8 else if N ≤ 59 then 6
  else if N ≤ 101 ∨ N = 107 ∨ N = 109 ∨ N = 127 then 5 else 4

theorem radius_fifteen {N : ℕ} (size : 31 < N) (units : (Nat.factorial 15).Coprime N) :
    HellyNumber N 15 (value15 N) := by
  by_cases big : 225 < N
  · have v : value15 N = 4 := by unfold value15; split_ifs <;> omega
    rw [v]
    apply primorial_formula (j := 3) (by decide) big
    · exact fun q p le => units.of_dvd_left (Nat.dvd_factorial p.pos le)
    all_goals norm_num [firstProduct,prod_range_succ,Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]
  have finite : ∀ n : Fin 226, 31 < n.val → (Nat.factorial 15).Coprime n.val →
      n.val = 37 ∨ n.val = 41 ∨ n.val = 43 ∨ n.val = 47 ∨ n.val = 53 ∨
      n.val = 59 ∨ n.val = 61 ∨ n.val = 67 ∨ n.val = 71 ∨ n.val = 73 ∨
      n.val = 79 ∨ n.val = 83 ∨ n.val = 89 ∨ n.val = 97 ∨ n.val = 101 ∨
      n.val = 103 ∨ n.val = 107 ∨ n.val = 109 ∨ n.val = 113 ∨ n.val = 127 ∨
      n.val = 131 ∨ n.val = 137 ∨ n.val = 139 ∨ n.val = 149 ∨ n.val = 151 ∨
      n.val = 157 ∨ n.val = 163 ∨ n.val = 167 ∨ n.val = 173 ∨ n.val = 179 ∨
      n.val = 181 ∨ n.val = 191 ∨ n.val = 193 ∨ n.val = 197 ∨ n.val = 199 ∨
      n.val = 211 ∨ n.val = 223 := by decide +kernel
  have e := finite ⟨N,by omega⟩ size units
  dsimp only at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact_37
  · exact exact_41
  · exact exact_43
  · exact exact_47
  · exact exact_53
  · exact exact_59
  · exact exact_61
  · exact exact_67
  · exact exact_71
  · exact exact_73
  · exact exact_79
  · exact exact_83
  · exact exact_89
  · exact exact_97
  · exact exact_101
  · exact exact_103
  · exact exact_107
  · exact exact_109
  · exact exact_113
  · exact exact_127
  · exact exact_131
  · exact exact_137
  · exact exact_139
  · exact exact_149
  · exact exact_151
  · exact exact_157
  · exact exact_163
  · exact exact_167
  · exact exact_173
  · exact exact_179
  · exact exact_181
  · exact exact_191
  · exact exact_193
  · exact exact_197
  · exact exact_199
  · exact exact_211
  · exact exact_223

end HellyNumbers.Search
