import Papers.TrimmedKeyl487.QRFlag
import Papers.TrimmedKeyl487.FlagDerivative

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

theorem qrTestVelocity (hb : B.IsHermitian)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : CMatrix (Fin d) → F}
    (hf : DifferentiableAt ℝ f U.val) :
    HasDerivAt (fun s => f (qrFlag B U s).val)
      (fderiv ℝ f U.val (U.val * TKBounds.qrTangent (TKBounds.flagConjugate B U.val))) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt (qrFlagVelocity B U hb)
    (qrUPathZero B U).symm

theorem qrTestAgreement (hb : B.IsHermitian)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : CMatrix (Fin d) → F}
    (hf : DifferentiableAt ℝ f U.val) :
    deriv (fun s => f (qrFlag B U s).val) 0 =
      deriv (fun s => f (flagCurve hb U s).val) 0 := by
  have he := HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt (flagCurveVelocity hb U)
    (congrArg Subtype.val (flagCurveZero hb U)).symm
  exact (qrTestVelocity B U hb hf).deriv.trans he.deriv.symm

end
end TrimmedKeyl487
