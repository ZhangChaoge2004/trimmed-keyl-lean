import Papers.TrimmedKeyl487.QRSkew
import Mathlib.Analysis.SpecialFunctions.Exponential

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

theorem qrProductVelocity : B * U.val = qrUD B U + U.val * qrRD B U := by
  have he := (qrUVelocity B U).mul (qrRVelocity B U)
  have hf : qrUPath B U * qrRPath B U = fun s : ℝ => exp (s • B) * U.val :=
    funext fun s => (qrPathForm B U s).2.2.2
  rw [hf,qrRPathZero,qrUPathZero,Matrix.mul_one] at he
  have hu : HasDerivAt (fun s : ℝ => exp (s • B)) B 0 := by
    simpa only [zero_smul,exp_zero,Matrix.one_mul] using!
      (hasDerivAt_exp_smul_const B (0:ℝ))
  exact (hu.mul_const U.val).unique he

theorem qrProductSplit : TKBounds.flagConjugate B U.val = qrX B U + qrRD B U := by
  have hu : U.valᴴ * U.val = 1 := (Unitary.mem_iff.mp U.property).1
  rw [TKBounds.flagConjugate,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,qrProductVelocity,
    Matrix.mul_add,← Matrix.mul_assoc,hu,Matrix.one_mul,qrX]

end
end TrimmedKeyl487
