import Papers.TrimmedKeyl487.WeightedJordan

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (sectorGenerator rawFlagRead weightedFlagRead donationCoefficient rightFlagDerivative
  qrTangent flagConjugate)
variable [NeZero d]

theorem ambientRaw (B : CMatrix (Fin d)) (hb : B.IsHermitian)
    (g : CMatrix (Fin d) → ℂ) (hc : ContDiff ℝ 1 g) :
    sectorGenerator h B * flagMoment h (fun U => g U.val) +
      flagMoment h (fun U => g U.val) * sectorGenerator h B =
    flagMoment h (fun U => 2 * rawFlagRead h B U.val * g U.val -
      rightFlagDerivative g (qrTangent (flagConjugate B U.val)) U.val) :=
  weightedJordan h B hb.eq g hc.continuous _
    (fun i j => TKBounds.rawHighestWeightFlow h B hb.eq i j g hc)

theorem ambientFlow (B : CMatrix (Fin d)) (hb : B.IsHermitian)
    (g : CMatrix (Fin d) → ℂ) (hc : ContDiff ℝ 1 g) (hg : stableOnRows h (fun U => g U.val)) :
    sectorGenerator h B * flagMoment h (fun U => g U.val) +
      flagMoment h (fun U => g U.val) * sectorGenerator h B =
    flagMoment h (fun U => 2 * weightedFlagRead (donationCoefficient h) B U.val * g U.val -
      rightFlagDerivative g (qrTangent (flagConjugate B U.val)) U.val) :=
  weightedJordan h B hb.eq g hc.continuous _
    (fun i j => TKBounds.highestWeightHaarFlow h B hb.eq i j g hc (stableOnPermutations h hg))

end
end TrimmedKeyl487
