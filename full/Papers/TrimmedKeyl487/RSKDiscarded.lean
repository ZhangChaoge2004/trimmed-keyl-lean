import Papers.TrimmedKeyl487.RSKDiagram

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

def rskLongCount (K : ℕ) := rowAt (rskShapeCols w) K

theorem rskLongRow {K : ℕ} (hk : K < d) :
    rskLongCount w K = rows (rskDiagram w) ⟨K,hk⟩ := rfl

theorem rskDiscarded (K : ℕ) : loss (rskDiagram w) K =
    ∑ j ∈ Finset.range (rskLongCount w K), rskHeight (rskTable (ofFn w)) j := by
  rw [loss,rskDiagramHeights]
  exact Fin.sum_univ_eq_sum_range (rskHeight (rskTable (ofFn w))) (rskLongCount w K)

theorem rskLongLower (K : ℕ) : rskLongCount w K * (K+1) ≤ loss (rskDiagram w) K := by
  rw [loss,rskDiagramHeights]
  exact discardedLower _ (rskShapeSorted w) K

end TrimmedKeyl487
