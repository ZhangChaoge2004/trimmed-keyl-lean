import Papers.TrimmedKeyl487.RSKNewRow

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin (n+1) → Fin d)

theorem rskRowsStep (i : Fin d) :
    rows (rskDiagram w) i = (if i = rskNewRow w then 1 else 0) +
      rows (rskDiagram (rskPrior w)) i := by
  rw [rskDiagramWidth,rskDiagramWidth,rskLastInsert,rskWidthStep]
  simp only [Fin.ext_iff,rskNewRow]

theorem rskNewRowStep :
    rows (rskDiagram w) (rskNewRow w) = 1 +
      rows (rskDiagram (rskPrior w)) (rskNewRow w) := by
  rw [rskRowsStep,ite_eq_left rfl]

end TrimmedKeyl487
