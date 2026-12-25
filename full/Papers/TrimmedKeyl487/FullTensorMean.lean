import Papers.TrimmedKeyl487.RowTensorMean

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem fullTensorMean (d n : ℕ) [NeZero d] :
    (∫ U, tensorPowMatrix (firstFlag U) n ∂rotations d) =
      (sectorDim (rowLabel d n) d : ℂ)⁻¹ • schurProjector (rowLabel d n) := by
  have h := rowTensorMean n (J:=(1 : CMatrix (Fin d))) (by simp)
  simpa only [planeDraw,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,tensorPowMatrix_one] using h

theorem pureTensorMean (n : ℕ) (hj : Jᴴ * J = 1) :
    (∫ W, ((planeKet hj W).tensorPower n).state.matrix ∂rotations b) =
      (sectorDim (rowLabel d n) b : ℂ)⁻¹ •
        (tensorPowMatrix (J * Jᴴ) n * schurProjector (rowLabel d n)) := by
  simp_rw [pureCopies,planeKetState]
  exact rowTensorMean n hj

end
end TrimmedKeyl487
