import Papers.TrimmedKeyl487.OURegular

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [MeasurableSpace E] {h g k : E → ℝ} {B C D : ℝ}

def meanGap (μ : Measure E) (h g : E → ℝ) := ∫ x, ‖h x - g x‖ ∂μ

theorem gapWeight (hh : BoundedWeight h B) (hg : BoundedWeight g C) :
    BoundedWeight (fun x => ‖h x - g x‖) (B+C) := by
  refine ⟨(hh.meas.sub hg.meas).norm,fun _ => norm_nonneg _,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hh.lo x,hg.lo x,hh.hi x,hg.hi x]

theorem meanGapSymm (μ : Measure E) (h g : E → ℝ) : meanGap μ h g = meanGap μ g h := by
  unfold meanGap
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => norm_sub_rev _ _)

theorem meanGapTri (μ : Measure E) [IsProbabilityMeasure μ]
    (hh : BoundedWeight h B) (hg : BoundedWeight g C) (hk : BoundedWeight k D) :
    meanGap μ h k ≤ meanGap μ h g + meanGap μ g k := by
  have hi := weightIntegrable (gapWeight hh hg) μ
  have hj := weightIntegrable (gapWeight hg hk) μ
  unfold meanGap
  rw [← integral_add hi hj]
  exact integral_mono (weightIntegrable (gapWeight hh hk) μ) (hi.add hj)
    (fun x => by simpa only [dist_eq_norm] using dist_triangle (h x) (g x) (k x))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem timeOUGapPoint (hh : BoundedWeight h B) (hg : BoundedWeight g C)
    (t : ℝ) (x : E) :
    ‖timeOU t h x - timeOU t g x‖ ≤ timeOU t (fun z => ‖h z - g z‖) x := by
  let u : E → E := fun z => Real.exp (-t) • x + Real.sqrt (1-Real.exp (-t)^2) • z
  have hu : Measurable u := measurable_const.add (measurable_id.const_smul _)
  let μ := stdGaussian E
  have hi := weightIntegrable (weightComp hh hu) μ
  have hj := weightIntegrable (weightComp hg hu) μ
  change ‖(∫ z, h (u z) ∂μ) - ∫ z, g (u z) ∂μ‖ ≤ ∫ z, ‖h (u z) - g (u z)‖ ∂μ
  rw [← integral_sub hi hj]
  exact norm_integral_le_integral_norm _

theorem timeOUGap (hh : BoundedWeight h B) (hg : BoundedWeight g C)
    {t : ℝ} (ht : 0 ≤ t) :
    meanGap (stdGaussian E) (timeOU t h) (timeOU t g) ≤ meanGap (stdGaussian E) h g := by
  have hu := gapWeight hh hg
  have hv := gapWeight (timeOUBounded hh t) (timeOUBounded hg t)
  unfold meanGap
  rw [← timeOUMass hu ht]
  exact integral_mono (weightIntegrable hv _) (weightIntegrable (timeOUBounded hu t) _)
    (timeOUGapPoint hh hg t)

end
end TrimmedKeyl487
