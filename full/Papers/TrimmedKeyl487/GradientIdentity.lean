import Papers.TrimmedKeyl487.GradientEnvelope

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem gradientInvolution (A : CMatrix (Fin d)) (ha : A*A=1) (U : FlagUnitary d) :
    gradientEnvelope h A U =
      ((∑ b, (h b).val:ℕ):ℝ) + rowCount h * (d:ℝ) := by
  rw [gradientEnvelope,ha,← orbitReadReal h U Matrix.isHermitian_one,Matrix.mul_one,
    orbitOutputTrace,trace_one,Fintype.card_fin,Complex.natCast_re,Complex.natCast_re]

end
end TrimmedKeyl487
