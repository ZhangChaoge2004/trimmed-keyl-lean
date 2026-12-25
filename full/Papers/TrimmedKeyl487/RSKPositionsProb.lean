import Papers.TrimmedKeyl487.RSKDisjointProb

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskPositionsJoint (p : Fin d → ℝ) (hn : ∑ i, p i = 1) (S : RSKIndexSets n c) :
    rskProb p (fun w => rskPositions w S.val) =
      ∏ i, rskProb p (fun w : Fin (c.blocksFun i) → Fin d => StrictAnti w) := by
  have he := rskDisjointProb p hn S (rskSortedLabels S) (fun _ => StrictAnti)
  simpa only [rskPositionsSorted] using he

theorem rskPositionsProb (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (S : RSKIndexSets n c) : rskProb p (fun w => rskPositions w S.val) ≤
      ∏ i, 1 / ((c.blocksFun i).factorial : ℝ) := by
  rw [rskPositionsJoint p hn]
  exact Finset.prod_le_prod₀ (fun _ _ => rskProbNonneg p hp _) fun _ _ => rskDescendingProb p hp hn _

end TrimmedKeyl487
