import Papers.TrimmedKeyl487.QRJordanEntry

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrRawContinuous (B : CMatrix (Fin d)) :
    Continuous (fun U : FlagUnitary d => TKBounds.rawFlagRead h B U.val) :=
  (TKBounds.weightedReadSmooth (TKBounds.unaveragedCoefficient (TKBounds.rowsOfColumns h))
    B).continuous.comp continuous_subtype_val

variable [NeZero d]

theorem qrRawIntegral (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g)
    (i j : ModelIndex h) :
    (∫ U, g U * (modelGen h B * keylDensity h U + keylDensity h U * modelGen h B) i j
      ∂flagHaar d) =
    ∫ U, (2 * TKBounds.rawFlagRead h B U.val * g U - flagCurveDerivative hb g U) *
      keylDensity h U i j ∂flagHaar d := by
  have hc := flagRegularContinuous hg
  have hq : Continuous (fun U => keylDensity h U i j) :=
    (TKBounds.flagEntryCLM i j).continuous.comp (keylContinuous h)
  have hj : Continuous (fun U => (modelGen h B * keylDensity h U +
      keylDensity h U * modelGen h B) i j) :=
    (TKBounds.flagEntryCLM i j).continuous.comp
      ((continuous_const.mul (keylContinuous h)).add ((keylContinuous h).mul continuous_const))
  have hd : Continuous (fun U => deriv (fun s => keylDensity h (flagCurve hb U s)) 0 i j) := by
    simp only [fun U => (qrDensityVelocity h U hb).deriv,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.mul (qrDirectionContinuous h hb i j)
  have h1 := (hc.mul hj).integrable_of_hasCompactSupport (μ:=flagHaar d)
    (HasCompactSupport.of_compactSpace _)
  have h2 := ((((continuous_const (y:=(2:ℂ))).mul (qrRawContinuous h B)).mul hc).sub
    (flagDerivativeContinuous hb hg)).mul hq
  have h3 := (hc.mul hd).integrable_of_hasCompactSupport (μ:=flagHaar d)
    (HasCompactSupport.of_compactSpace _)
  have h4 := ((flagDerivativeContinuous hb hg).add (hc.mul (qrDivergenceContinuous hb))).mul hq
  rw [← sub_eq_zero]
  refine Eq.trans (integral_sub h1 (h2.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm ?_
  refine Eq.trans ?_ ((integral_add h3 (h4.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).trans
      (add_eq_zero_iff_eq_neg.mpr (qrDensityParts h hb hg i j)))
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => qrRawPoint h hb g U i j)

end
end TrimmedKeyl487
