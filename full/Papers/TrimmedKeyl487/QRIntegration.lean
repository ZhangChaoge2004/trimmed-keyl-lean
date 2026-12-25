import Papers.TrimmedKeyl487.QRAverageWeight

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem qrIntegration (hb : B.IsHermitian) {g : FlagUnitary d → ℂ}
    (hg : flagRegular g) (hi : stableOnRows h g) :
    modelGen h B * keylWeighted h g + keylWeighted h g * modelGen h B =
    keylWeighted h (fun U =>
      2 * TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val * g U -
      flagCurveDerivative hb g U) :=
  (qrRaw h hb hg).trans (qrAverageWeight h hb (flagRegularContinuous hg) hi
    (flagDerivativeContinuous hb hg))

end
end TrimmedKeyl487
