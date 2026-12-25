import Papers.TrimmedKeyl487.KeylJordan

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (rawFlagRead unaveragedCoefficient rowsOfColumns weightedFlagRead donationCoefficient)
variable [NeZero d]

theorem keylRaw {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {g : FlagUnitary d → ℂ} (hg : flagRegular g) :
    modelGen h B * keylWeighted h g + keylWeighted h g * modelGen h B =
    keylWeighted h (fun U => 2 * rawFlagRead h B U.val * g U - flagCurveDerivative hb g U) := by
  have hc : Continuous (fun U : FlagUnitary d => rawFlagRead h B U.val) :=
    (TKBounds.weightedReadSmooth (unaveragedCoefficient (rowsOfColumns h)) B).continuous.comp
      continuous_subtype_val
  exact keylJordan h hb (flagRegularContinuous hg)
    (((continuous_const.mul hc).mul (flagRegularContinuous hg)).sub (flagDerivativeContinuous hb hg))
    (groupRaw h hb hg)

theorem keylFlow {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {g : FlagUnitary d → ℂ} (hg : flagRegular g) (hi : stableOnRows h g) :
    modelGen h B * keylWeighted h g + keylWeighted h g * modelGen h B =
    keylWeighted h (fun U => 2 * weightedFlagRead (donationCoefficient h) B U.val * g U -
      flagCurveDerivative hb g U) := by
  have hc : Continuous (fun U : FlagUnitary d => weightedFlagRead (donationCoefficient h) B U.val) :=
    (TKBounds.weightedReadSmooth _ B).continuous.comp continuous_subtype_val
  exact keylJordan h hb (flagRegularContinuous hg)
    (((continuous_const.mul hc).mul (flagRegularContinuous hg)).sub (flagDerivativeContinuous hb hg))
    (groupFlow h hb hg hi)

end
end TrimmedKeyl487
