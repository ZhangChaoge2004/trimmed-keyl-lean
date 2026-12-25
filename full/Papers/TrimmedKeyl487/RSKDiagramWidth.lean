import Papers.TrimmedKeyl487.RSKTranspose

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskDiagramWidth (i : Fin d) :
    rows (rskDiagram w) i = rskWidth (rskTable (ofFn w)) i.val := by
  have hw := rskWidthBound (rskTable (ofFn w)) i.val
  rw [← (rskTablePerm (ofFn w)).length_eq,length_ofFn] at hw
  rw [rskDiagramRows,Finset.card_filter]
  simp_rw [rskTranspose (rskTableColumns (ofFn w))]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < rskWidth (rskTable (ofFn w)) i.val
    then 1 else 0) n,rskRowColumns,min_eq_right hw]

end TrimmedKeyl487
