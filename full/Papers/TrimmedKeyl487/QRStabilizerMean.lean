import Papers.TrimmedKeyl487.QRStableDensity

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

theorem qrStabilizerMean (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hi : stableOnRows h g)
    (U : FlagUnitary d) (i j : ModelIndex h) :
    (∫ W : rowStabilizer h, TKBounds.rawFlagRead h B (U * W.val).val *
      (g (U * W.val) * keylDensity h (U * W.val) i j) ∂stabilizerHaar h) =
    TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val *
      (g U * keylDensity h U i j) := by
  simp only [hi U,qrStableDensity,integral_mul_const,stabilizerDonation h hb U]

end
end TrimmedKeyl487
