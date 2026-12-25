import Papers.TrimmedKeyl487.QRProductDerivative

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
local instance {s : ℕ} : MeasurableSpace (FlagUnitary s) := borel _
local instance {s : ℕ} : BorelSpace (FlagUnitary s) := ⟨rfl⟩
local instance {s : ℕ} [NeZero s] : CompactSpace (FlagUnitary s) := TKBounds.flagUnitaryCompact s
local instance {s : ℕ} [NeZero s] : IsProbabilityMeasure (flagHaar s) := TKBounds.flagHaarProbability s
variable [NeZero d]

theorem qrProjectorParts (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g)
    (i j : ModelIndex h) :
    (∫ U, g U * qrDirection h U hb i j ∂flagHaar d) =
    -(∫ U, (flagCurveDerivative hb g U + g U * qrDivergence B U) *
      qrProjector h U i j ∂flagHaar d) := by
  have hc := flagRegularContinuous hg
  have h1 := (hc.mul (qrDirectionContinuous h hb i j)).integrable_of_hasCompactSupport
    (μ:=flagHaar d) (HasCompactSupport.of_compactSpace _)
  have h2 := (((flagDerivativeContinuous hb hg).add (hc.mul (qrDivergenceContinuous hb))).mul
    (flagRegularContinuous (qrProjectorRegular h i j))).integrable_of_hasCompactSupport
    (μ:=flagHaar d) (HasCompactSupport.of_compactSpace _)
  rw [← add_eq_zero_iff_eq_neg]
  refine Eq.trans (integral_add h1 h2).symm ?_
  refine Eq.trans ?_ (qrScalarParts hb (qrProductRegular hg (qrProjectorRegular h i j)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Pi.mul_apply,Pi.add_apply,qrProductDerivative h hb hg U i j]
  ring

end
end TrimmedKeyl487
