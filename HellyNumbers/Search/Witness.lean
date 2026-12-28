import HellyNumbers.Boundary

/-! # Small executable certificates of minimality -/

namespace HellyNumbers.Search

/-- The witnesses need only cover the deletions. We always rule out
a full fit over the entire residue ring. -/
def passes (N h a : ℕ) (u : List ℕ) : Bool :=
  decide (a.Coprime N) &&
    u.all fun i => decide (min (a * i % N) (N - a * i % N) ≤ h)

def certificate (N h : ℕ) (u w : List ℕ) : Bool :=
  (u.all fun i => decide (i.Coprime N)) &&
  (!(List.range N).any (fun a => passes N h a u)) &&
  u.all fun i => w.any fun a => decide (a < N) &&
    passes N h a (u.filter (· != i))

variable {N h : ℕ} {u w : List ℕ}

theorem passes_iff (a : ℕ) : passes N h a u = true ↔ test N h a u.toFinset = true := by
  simp [passes,test]

theorem certificate_sound [NeZero N] (big : 2 * h < N) (ok : certificate N h u w = true) :
    Critical N h u.toFinset := by
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    List.any_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun i hi => (ZMod.isUnit_iff_coprime ..).mpr (ok.1.1 i (List.mem_toFinset.mp hi)),?_,?_⟩
  · rw [fits_test big]
    rintro ⟨a,ha⟩
    have hit := List.any_eq_true.mpr
      (show ∃ x ∈ List.range N, passes N h x u = true from
        ⟨a.val,List.mem_range.mpr a.isLt,(passes_iff _).mpr ha⟩)
    exact Bool.false_ne_true (ok.1.2.symm.trans hit)
  intro i hi
  obtain ⟨a,_,lt,hit⟩ := ok.2 i (List.mem_toFinset.mp hi)
  rw [fits_test big]
  refine ⟨⟨a,lt⟩,?_⟩
  have e : u.toFinset.erase i = (u.filter (· != i)).toFinset := by
    ext; simp [and_comm]
  rw [e]
  exact (passes_iff _).mp hit

theorem certificate_iff [NeZero N] (big : 2 * h < N) :
    certificate N h u (List.range N) = true ↔ Critical N h u.toFinset := by
  refine ⟨certificate_sound big, fun c => ?_⟩
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    List.any_eq_true,decide_eq_true_eq]
  refine ⟨⟨fun i hi => (ZMod.isUnit_iff_coprime ..).mp (c.unit _ (List.mem_toFinset.mpr hi)),?_⟩,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨a,ha,pass⟩ := List.any_eq_true.mp hit
    exact c.bad ((fits_test big).mpr ⟨⟨a,List.mem_range.mp ha⟩,(passes_iff _).mp pass⟩)
  intro i hi
  obtain ⟨a,ha⟩ := (fits_test big).mp (c.drop i (List.mem_toFinset.mpr hi))
  refine ⟨a,List.mem_range.mpr a.isLt,a.isLt,(passes_iff _).mpr ?_⟩
  have e : (u.filter (· != i)).toFinset = u.toFinset.erase i := by
    ext; simp [and_comm]
  rw [e]
  exact ha

end HellyNumbers.Search
