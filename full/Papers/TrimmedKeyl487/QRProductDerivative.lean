import Papers.TrimmedKeyl487.QRRegularEntry

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrProductDerivative (hb : B.IsHermitian) {g : FlagUnitary d → ℂ}
    (hg : flagRegular g) (U : FlagUnitary d) (i j : ModelIndex h) :
    flagCurveDerivative hb (fun V => g V * qrProjector h V i j) U =
      flagCurveDerivative hb g U * qrProjector h U i j + g U * qrDirection h U hb i j := by
  have he := ((qrWeightVelocity hb hg U).mul
    (qrWeightVelocity hb (qrProjectorRegular h i j) U)).deriv
  simpa only [flagCurveZero,qrProjectorEntry] using! he

theorem qrDirectionContinuous (hb : B.IsHermitian) (i j : ModelIndex h) :
    Continuous (fun U => qrDirection h U hb i j) := by
  have he := flagDerivativeContinuous hb (qrProjectorRegular h i j)
  exact he.congr (fun U => qrProjectorEntry h hb U i j)

theorem qrDivergenceContinuous (hb : B.IsHermitian) : Continuous (qrDivergence B) := by
  have hc : Continuous (fun U : FlagUnitary d => flagConjugate B U.val) :=
    (continuous_subtype_val.star.mul continuous_const).mul continuous_subtype_val
  have he : qrDivergence B = _ := funext (fun U => qrDivergenceStaircase U hb)
  rw [he]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((TKBounds.flagEntryCLM i i).continuous.comp hc))

end
end TrimmedKeyl487
