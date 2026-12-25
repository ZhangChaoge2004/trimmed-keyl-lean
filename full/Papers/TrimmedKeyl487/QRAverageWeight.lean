import Papers.TrimmedKeyl487.QRAverageTerm

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

open TKBounds (rawFlagRead weightedFlagRead donationCoefficient)

theorem qrSeparateWeight {f g z : FlagUnitary d → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hz : Continuous z) (i j : ModelIndex h) :
    keylWeighted h (fun U => 2 * f U * g U - z U) i j =
    2 * (∫ U, f U * (g U * keylDensity h U i j) ∂flagHaar d) - keylWeighted h z i j := by
  have hc : Continuous (fun U => keylDensity h U i j) :=
    (TKBounds.flagEntryCLM i j).continuous.comp (keylContinuous h)
  have h1 : Integrable (fun U => 2 * (f U * (g U * keylDensity h U i j))) (flagHaar d) :=
    (continuous_const.mul (hf.mul (hg.mul hc))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun U => z U * keylDensity h U i j) (flagHaar d) :=
    (hz.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [keylWeighted,sub_mul,mul_assoc,integral_sub h1 h2,integral_const_mul]

theorem qrAverageWeight (hb : B.IsHermitian) {g z : FlagUnitary d → ℂ}
    (hg : Continuous g) (hi : stableOnRows h g) (hz : Continuous z) :
    keylWeighted h (fun U => 2 * rawFlagRead h B U.val * g U - z U) =
    keylWeighted h (fun U => 2 * weightedFlagRead (donationCoefficient h) B U.val * g U -
      z U) := by
  have hc : Continuous (fun U : FlagUnitary d => weightedFlagRead (donationCoefficient h) B U.val) :=
    (TKBounds.weightedReadSmooth _ B).continuous.comp continuous_subtype_val
  ext i j
  rw [qrSeparateWeight h (qrRawContinuous h B) hg hz,qrSeparateWeight h hc hg hz,
    qrAverageTerm h hb hg hi]

end
end TrimmedKeyl487
