import Papers.TrimmedKeyl487.EmptyColumns

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k K : ℕ} {h : Fin k → Fin (d+1)}

theorem shortDimension (hz : rowAt h K = 0) :
    Fintype.card (ModelIndex (shortCols h K)) = Fintype.card (ModelIndex h) := by
  have hh (r : ℕ) (hr : r ≤ k) (he : r = 0) :
      Fintype.card (ModelIndex (fun i : Fin (k-r) => h ⟨r+i.val,by omega⟩)) =
      Fintype.card (ModelIndex h) := by
    subst r
    have ha : (fun i : Fin (k-0) => h ⟨0+i.val,by omega⟩) = h := by
      funext i
      exact congrArg h (Fin.ext (Nat.zero_add _))
    rw [ha]
    rfl
  exact hh _ (rowAtBound h K) hz

end
end TrimmedKeyl487
