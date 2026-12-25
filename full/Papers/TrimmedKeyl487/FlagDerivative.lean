import Papers.TrimmedKeyl487.FlagCurve

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)}

def flagCurveDerivative (hb : B.IsHermitian) (g : FlagUnitary d → ℂ) (U : FlagUnitary d) :=
  deriv (fun s => g (flagCurve hb U s)) 0

theorem extensionDerivative (hb : B.IsHermitian) (g : FlagUnitary d → ℂ)
    {f : CMatrix (Fin d) → ℂ} (hf : ContDiff ℝ 1 f) (he : ∀ V : FlagUnitary d, f V.val = g V)
    (U : FlagUnitary d) :
    HasDerivAt (fun s => g (flagCurve hb U s))
      (TKBounds.rightFlagDerivative f (TKBounds.qrTangent (TKBounds.flagConjugate B U.val)) U.val)
      0 := by
  have hx := flagCurveVelocity hb U
  have hy := HasFDerivAt.comp_hasDerivAt 0
    ((hf.differentiable (by norm_num)).differentiableAt (x:=(flagCurve hb U 0).val)).hasFDerivAt hx
  simpa only [Function.comp_def,he,flagCurveZero,TKBounds.rightFlagDerivative] using hy

theorem extensionFree (hb : B.IsHermitian) (g : FlagUnitary d → ℂ)
    {f : CMatrix (Fin d) → ℂ} (hf : ContDiff ℝ 1 f) (he : ∀ V : FlagUnitary d, f V.val = g V) :
    (fun U : FlagUnitary d =>
      TKBounds.rightFlagDerivative f (TKBounds.qrTangent (TKBounds.flagConjugate B U.val)) U.val)
    = flagCurveDerivative hb g :=
  funext fun U => (extensionDerivative hb g hf he U).deriv.symm

end
end TrimmedKeyl487
