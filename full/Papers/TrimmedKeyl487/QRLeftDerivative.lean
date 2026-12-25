import Papers.TrimmedKeyl487.QRWeightDerivative

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrGeneratorVelocity (B : CMatrix (Fin d)) :
    HasDerivAt (fun s : ℝ => exp (s • modelGen h B)) (modelGen h B) 0 := by
  simpa only [zero_smul,exp_zero,Matrix.one_mul] using!
    (hasDerivAt_exp_smul_const (modelGen h B) (0:ℝ))

theorem qrLeftDerivative (B : CMatrix (Fin d)) :
    HasDerivAt (fun s : ℝ =>
      exp (s • modelGen h B) * qrProjector h U * exp (s • modelGen h B))
      (modelGen h B * qrProjector h U + qrProjector h U * modelGen h B) 0 := by
  have he := qrGeneratorVelocity h B
  simpa only [zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one] using!
    (he.mul_const (qrProjector h U)).mul he

end
end TrimmedKeyl487
