import Papers.TrimmedKeyl487.QRScalarParts
import Papers.TrimmedKeyl487.KeylJordan

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrProjectorRegular (i j : ModelIndex h) :
    flagRegular (fun U => qrProjector h U i j) := by
  exact restrictRegular ((TKBounds.flagEntryCLM i j).contDiff.comp (qrProjectorSmooth h))

theorem qrProductRegular {f g : FlagUnitary d → ℂ} (hf : flagRegular f) (hg : flagRegular g) :
    flagRegular (fun U => f U * g U) := by
  obtain ⟨a,ha,he⟩ := flagExtension hf
  obtain ⟨b,hb,hi⟩ := flagExtension hg
  simpa only [he,hi] using (restrictRegular (ha.mul hb))

theorem qrProjectorEntry (hb : B.IsHermitian) (U : FlagUnitary d) (i j : ModelIndex h) :
    flagCurveDerivative hb (fun V => qrProjector h V i j) U = qrDirection h U hb i j := by
  have he := (TKBounds.flagEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0
    (qrDirectionVelocity h U hb)
  exact he.deriv

end
end TrimmedKeyl487
