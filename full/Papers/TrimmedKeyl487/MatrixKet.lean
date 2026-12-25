import Papers.TrimmedKeyl487.CodeState
import QIT.States.Purification.Gram

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def matrixVec (W : Matrix I J ℂ) : I × J → ℂ := fun z => W z.1 z.2

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem matrixMarginal (W : Matrix I J ℂ) :
    partialTraceB (rankOneMatrix (matrixVec W)) = W * Wᴴ := by
  ext i j
  simp [partialTraceB,rankOneMatrix_apply,matrixVec,Matrix.mul_apply]

omit [DecidableEq I] [DecidableEq J] in
theorem matrixVecTrace (W : Matrix I J ℂ) :
    (rankOneMatrix (matrixVec W)).trace = (W * Wᴴ).trace := by
  rw [← partialTraceB_trace,matrixMarginal]

def matrixKet (W : Matrix I J ℂ) (ht : (W * Wᴴ).trace = 1) : PureVector (I × J) where
  amp := matrixVec W
  trace_rankOne_eq_one := (matrixVecTrace W).trans ht

theorem matrixKetPurifies (W : Matrix I J ℂ) (ht : (W * Wᴴ).trace = 1) :
    ((matrixKet W ht).reindex (Equiv.prodComm I J)).Purifies
      (⟨W*Wᴴ,Matrix.posSemidef_self_mul_conjTranspose W,ht⟩ : State I) := by
  rw [PureVector.purifies_iff,PureVector.state_matrix,
    PureVector.partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose]
  rfl

end
end TrimmedKeyl487
