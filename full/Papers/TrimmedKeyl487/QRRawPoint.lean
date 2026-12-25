import Papers.TrimmedKeyl487.QRRawCoefficient

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrRawPoint (hb : B.IsHermitian) (g : FlagUnitary d → ℂ) (U : FlagUnitary d)
    (i j : ModelIndex h) :
    g U * (modelGen h B * keylDensity h U + keylDensity h U * modelGen h B) i j -
      (2 * TKBounds.rawFlagRead h B U.val * g U - flagCurveDerivative hb g U) *
        keylDensity h U i j =
    g U * deriv (fun s => keylDensity h (flagCurve hb U s)) 0 i j +
      (flagCurveDerivative hb g U + g U * qrDivergence B U) * keylDensity h U i j := by
  rw [qrDensityDifferential h U hb,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    ← qrRawCoefficient h hb U]
  ring

end
end TrimmedKeyl487
