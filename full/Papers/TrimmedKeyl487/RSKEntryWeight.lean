import Papers.TrimmedKeyl487.RSKTableByRows

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskEntryWeight (p : Fin d → ℝ) (t : RSKImage a) :
    rskTableWeight p t.val = ∏ i, ∏ b, p (rskEntry t i b) := by
  rw [rskTableByRows p t.val d (rskImageLength t)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← rskEntryList,List.map_ofFn,List.prod_ofFn]
  rfl

end TrimmedKeyl487
