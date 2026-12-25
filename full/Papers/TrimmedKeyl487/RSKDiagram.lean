import Papers.TrimmedKeyl487.RSKShapeCols
import Papers.TrimmedKeyl487.ColumnLoss

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

def rskDiagram : Diagram d n :=
  ⟨rowSize (rskShapeCols w),rowSizeAntitone _,
    (boxesByRows (rskShapeCols w)).trans (rskShapeCount w)⟩

theorem rskDiagramHeights : heights (rskDiagram w) = rskShapeCols w :=
  columnRecover _ (rskShapeSorted w)

theorem rskDiagramRows (i : Fin d) :
    rows (rskDiagram w) i = (Finset.univ.filter
      (fun j : Fin n => i.val < rskHeight (rskTable (ofFn w)) j.val)).card := rfl

end TrimmedKeyl487
