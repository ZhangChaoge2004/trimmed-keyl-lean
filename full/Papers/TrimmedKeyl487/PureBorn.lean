import Papers.TrimmedKeyl487.RowBorn
import Papers.TrimmedKeyl487.PureCopies
import QIT.States.Purification.PureGeometry

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} [NeZero d]

def firstPure (U : Rotation d) : PureVector (Fin d) where
  amp := firstColumn U
  trace_rankOne_eq_one := by
    change (vecMulVec (firstColumn U) (star (firstColumn U))).trace = 1
    rw [← firstOuter,firstFlagTrace]

theorem firstPureState (U : Rotation d) : (firstPure U).state.matrix = firstFlag U :=
  (firstOuter U).symm

theorem pureShare (ψ : PureVector (Fin d)) (U : Rotation d) :
    flagShare ψ.state.matrix U = ‖(firstPure U).overlap ψ‖^2 := by
  rw [flagShare,trace_mul_comm,← firstPureState,PureVector.state_matrix,PureVector.state_matrix,
    PureVector.rankOneMatrix_mul_trace_re_eq_overlapSq,PureVector.overlapSq_eq_normSq,
    Complex.normSq_eq_norm_sq]

theorem pureBorn (hn : 0 < n) (ψ : PureVector (Fin d)) (a : Diagram d n) (U : Rotation d) :
    (fullEffect a U * (ψ.tensorPower n).state.matrix).trace.re =
      if a = rowLabel d n then
        (sectorDim (rowLabel d n) d : ℝ) * ‖(firstPure U).overlap ψ‖^(2*n) else 0 := by
  rw [pureCopies,rankOneBorn hn ψ.state_matrix_isHermitian ψ.state_matrix_rank_le_one,pureShare,pow_mul]

end
end TrimmedKeyl487
