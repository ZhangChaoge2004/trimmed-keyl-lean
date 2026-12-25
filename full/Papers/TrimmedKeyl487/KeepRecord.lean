import Papers.TrimmedKeyl487.PureBorn
import Papers.TrimmedKeyl487.Protocol

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)}

theorem rowKeeps (d : ℕ) [NeZero d] (hn : 0 < n) :
    (∑ b, (shortCols (heights (rowLabel d n)) (cutoff d n) b).val) = n := by
  have ht := trimmedSize _ (heightsSorted (rowLabel d n)) (cutoff d n)
  rw [heightsSum,(rowCut _ (cutoffBounds (Nat.pos_of_ne_zero (NeZero.ne d)) hn).1).2,
    add_zero] at ht
  exact ht.symm

theorem keepRecord (hn : 0 < n) :
    sectorRecord (rowLabel d n) = Prod.mk (rowLabel d n) := by
  funext U
  change (rowLabel d n,recordedFlag (heights (rowLabel d n)) (cutoff d n) U) = _
  rw [recordedFlag,rowKeeps d hn,ite_eq_right hn.ne']

end
end TrimmedKeyl487
