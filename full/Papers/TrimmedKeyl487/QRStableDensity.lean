import Papers.TrimmedKeyl487.QRRaw

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrStableDensity (U : FlagUnitary d) (W : rowStabilizer h) :
    keylDensity h (U * W.val) = keylDensity h U := by
  rw [keylCompression,keylCompression,stabilizerProjector h W.property U]

theorem qrStableProjector (U : FlagUnitary d) (W : rowStabilizer h) :
    qrProjector h (U * W.val) = qrProjector h U := by
  have he := qrStableDensity h U W
  rw [qrDensityProjector,qrDensityProjector] at he
  have hp : 0 < Fintype.card (ModelIndex h) := by
    simpa [ModelIndex] using modelDimPos h
  exact smul_right_injective _ (show (Fintype.card (ModelIndex h) : ℂ) ≠ 0 by
    exact_mod_cast hp.ne') he

end
end TrimmedKeyl487
