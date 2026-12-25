import Papers.TrimmedKeyl487.SymmetricTrace

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem symmetricMean (n : ℕ) (hj : Jᴴ * J = 1) :
    (∫ W, ((planeKet hj W).tensorPower n).state.matrix ∂rotations b) =
      ((n+b-1).choose n : ℂ)⁻¹ • symmetricPlane n (J * Jᴴ) := by
  have h : b ≤ d := planeRankBound (isoPlane hj)
  rw [pureTensorMean n hj,symmRow,rowBinomial n h]
  rfl

theorem symmetricMeanNormalized (n : ℕ) (hj : Jᴴ * J = 1) :
    (∫ W, ((planeKet hj W).tensorPower n).state.matrix ∂rotations b) =
      (symmetricPlane n (J * Jᴴ)).trace⁻¹ • symmetricPlane n (J * Jᴴ) := by
  rw [symmetricPlaneTrace n hj,symmetricMean n hj]

end
end TrimmedKeyl487
