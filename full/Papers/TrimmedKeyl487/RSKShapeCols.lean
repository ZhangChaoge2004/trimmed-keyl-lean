import Papers.TrimmedKeyl487.RSKBoxCount

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

def rskShapeCols (j : Fin n) : Fin (d+1) :=
  ⟨rskHeight (rskTable (ofFn w)) j.val,Nat.lt_succ_of_le (rskHeightBound w j.val)⟩

theorem rskShapeSorted : Antitone (rskShapeCols w) :=
  fun _ _ h => Fin.le_def.mpr (rskHeightSorted _ (Fin.le_def.mp h))

theorem rskShapeCount : ∑ j, (rskShapeCols w j).val = n :=
  (Fin.sum_univ_eq_sum_range (rskHeight (rskTable (ofFn w))) n).trans (rskBoxCount w)

end TrimmedKeyl487
