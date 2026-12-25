import Papers.TrimmedKeyl487.QRRawIntegral

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem qrRaw (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g) :
    modelGen h B * keylWeighted h g + keylWeighted h g * modelGen h B =
    keylWeighted h (fun U => 2 * TKBounds.rawFlagRead h B U.val * g U -
      flagCurveDerivative hb g U) := by
  ext i j
  exact (qrJordanEntry h (modelGen h B) (flagRegularContinuous hg) i j).trans
    (qrRawIntegral h hb hg i j)

end
end TrimmedKeyl487
