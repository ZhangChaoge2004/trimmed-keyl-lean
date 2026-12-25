import Papers.TrimmedKeyl487.QRStabilizerIntegral

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

open TKBounds (rawFlagRead weightedFlagRead donationCoefficient)

theorem qrAverageTerm (hb : B.IsHermitian) {g : FlagUnitary d → ℂ}
    (hg : Continuous g) (hi : stableOnRows h g) (i j : ModelIndex h) :
    (∫ U, rawFlagRead h B U.val * (g U * keylDensity h U i j) ∂flagHaar d) =
    ∫ U, weightedFlagRead (donationCoefficient h) B U.val * (g U * keylDensity h U i j)
      ∂flagHaar d := by
  have hc : Continuous (fun U => keylDensity h U i j) :=
    (TKBounds.flagEntryCLM i j).continuous.comp (keylContinuous h)
  refine (qrStabilizerIntegral h ((qrRawContinuous h B).mul (hg.mul hc))).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => qrStabilizerMean h hb hi U i j)

end
end TrimmedKeyl487
