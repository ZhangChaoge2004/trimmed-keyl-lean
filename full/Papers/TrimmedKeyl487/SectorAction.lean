import Papers.TrimmedKeyl487.PlaneDrawAverage

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

omit [NeZero d] in
theorem sectorAction (a : Diagram d n) (X : CMatrix (Fin d)) :
    sectorLift a (repAction a X) = tensorPowMatrix X n * schurProjector a := by
  change (∑ j, jointEmbedding a j * repAction a X * (jointEmbedding a j)ᴴ) =
    tensorPowMatrix X n * (∑ j, jointEmbedding a j * (jointEmbedding a j)ᴴ)
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc,jointTensor]

omit [NeZero d] in
theorem sectorTotal (X : CMatrix (Fin d)) (n : ℕ) :
    (∑ a : Diagram d n, sectorLift a (repAction a X)) = tensorPowMatrix X n := by
  simp_rw [sectorAction]
  rw [← Matrix.mul_sum,labelsComplete,Matrix.mul_one]

end
end TrimmedKeyl487
