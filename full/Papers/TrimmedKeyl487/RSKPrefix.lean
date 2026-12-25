import Papers.TrimmedKeyl487.RSKStandardTable

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
theorem rskStampTake (w : List α) (m : ℕ) :
    (rskStandardize w).take m = rskStandardize (w.take m) := by
  apply List.ext_getElem
  · simp [rskStandardize]
  · intro i hi hj
    simp [rskStandardize,getElem_zipIdx]

theorem rskPrefix (w : List α) (m : ℕ) :
    (rskWord (rskTable ((rskStandardize w).take m))).Pairwise rskEarlier ∧
    rskForget (rskTable ((rskStandardize w).take m)) = rskTable (w.take m) ∧
    (rskTable ((rskStandardize w).take m)).map List.length =
      (rskTable (w.take m)).map List.length := by
  rw [rskStampTake]
  exact ⟨(rskStandardTable _).1,(rskStandardTable _).2,rskStandardShape _⟩

end TrimmedKeyl487
