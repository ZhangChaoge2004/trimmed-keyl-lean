import Papers.TrimmedKeyl487.RowLabel
import Papers.TrimmedKeyl487.JointBlocks
import QIT.Core.Pure

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} [NeZero d]

theorem outsideRow {ρ : CMatrix (Fin d)} (hr : ρ.rank ≤ 1)
    {a : Diagram d n} (ha : a ≠ rowLabel d n) : repAction a ρ = 0 :=
  sectorMissing a (fun hh => ha (rowOnly a hh)) hr

theorem rowMass (n : ℕ) {ρ : CMatrix (Fin d)} (ht : ρ.trace = 1) (hr : ρ.rank ≤ 1) :
    physicalWeight (rowLabel d n) ρ = 1 := by
  have h := physicalNormalization n ht
  rw [Finset.sum_eq_single (rowLabel d n)] at h
  · exact h
  · intro a _ ha
    rw [physicalWeight,outsideRow hr ha,trace_zero,mul_zero]
  · simp

theorem pureRowLaw (ψ : PureVector (Fin d)) (a : Diagram d n) :
    (blockState (jointBlocks d n) a ψ.state.matrix).trace =
      if a = rowLabel d n then 1 else 0 := by
  rw [jointProbability]
  split
  next ha => rw [ha,rowMass n ψ.state.trace_eq_one ψ.state_matrix_rank_le_one]
  next ha => rw [physicalWeight,outsideRow ψ.state_matrix_rank_le_one ha,trace_zero,mul_zero]

end
end TrimmedKeyl487
