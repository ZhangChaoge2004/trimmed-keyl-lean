import Papers.TrimmedKeyl487.Sector
import Papers.TrimmedKeyl487.Shape

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} [NeZero d]

def rowLabel (d n : ℕ) [NeZero d] : Diagram d n :=
  ⟨fun i => if i = 0 then n else 0, by
    intro i j hij
    by_cases hj : j = 0
    · subst j
      have hi : i = 0 := le_antisymm hij (Fin.zero_le _)
      rw [hi]
    · simp [hj],by simp⟩

theorem rowLabelSize (i : Fin d) : rows (rowLabel d n) i = if i = 0 then n else 0 := rfl

theorem rowHeight (p : Fin n) : shapeGrid (rowLabel d n) p = 1 := by
  change (Finset.univ.filter (fun i : Fin d => p.val < rows (rowLabel d n) i)).card = 1
  have he : (Finset.univ.filter (fun i : Fin d => p.val < rows (rowLabel d n) i)) = {0} := by
    ext i
    rw [Finset.mem_filter,Finset.mem_singleton,rowLabelSize]
    by_cases hi : i = 0 <;> simp [hi,p.isLt]
  rw [he,Finset.card_singleton]

theorem rowOnly (a : Diagram d n) (h : ∀ p, shapeGrid a p ≤ 1) : a = rowLabel d n := by
  apply rowsInjective
  funext i
  have ht := (pureShape (heights a) h).1 i
  rw [heightsRows,heightsSum] at ht
  simpa only [rowLabelSize,Fin.val_eq_zero_iff] using ht

theorem rowCut (K : ℕ) (hk : 1 ≤ K) :
    rowAt (heights (rowLabel d n)) K = 0 ∧ discarded (heights (rowLabel d n)) K = 0 := by
  have h := (pureShape (heights (rowLabel d n)) (fun i => (rowHeight i).le)).2 K hk
  exact ⟨h,(noLongColumn _ (heightsSorted _) _ h).2⟩

end
end TrimmedKeyl487
