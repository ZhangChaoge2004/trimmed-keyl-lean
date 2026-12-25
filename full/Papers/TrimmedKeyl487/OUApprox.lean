import Papers.TrimmedKeyl487.OUContinuous

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B : ℝ}

theorem timeOUApprox (hh : BoundedWeight h B) :
    Tendsto (fun s => meanGap (stdGaussian E) (timeOU s h) h) (𝓝[≥] 0) (𝓝 0) := by
  let μ := stdGaussian E
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨g,C,hc,hg,hd⟩ := approximateWeight hh (show 0 < ε/4 by positivity)
  have hc' := (timeOUContinuousGap hg hc).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,
    hc'.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with s hs hu
  change 0 ≤ s at hs
  change meanGap μ (timeOU s g) g < ε/2 at hu
  have h1 := meanGapTri μ (timeOUBounded hh s) (timeOUBounded hg s) hh
  have h2 := meanGapTri μ (timeOUBounded hg s) hg hh
  rw [meanGapSymm μ g h] at h2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ meanGap μ (timeOU s h) h from
    integral_nonneg (fun _ => norm_nonneg _))]
  change meanGap μ (timeOU s h) h < ε
  linarith only [h1,h2,hu,hd,timeOUGap hh hg hs]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shiftGapBound (μ : Measure E) [IsProbabilityMeasure μ] (hh : BoundedWeight h B)
    {κ : ℝ} (hk : 0 ≤ κ) : meanGap μ (shiftDensity κ h) h ≤ κ*(1+B) := by
  have h0 (x : E) : ‖shiftDensity κ h x - h x‖ ≤ κ*(1+B) := by
    have hb := (hh.lo x).trans (hh.hi x)
    have he : shiftDensity κ h x - h x = κ*(1-h x)/(1+κ) := by
      unfold shiftDensity
      field_simp
      ring
    rw [he,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hk,abs_of_pos (by positivity : 0 < 1+κ)]
    refine (div_le_self (by positivity) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hk)
    rw [abs_le]
    constructor <;> linarith [hh.hi x,hh.lo x]
  have hi := weightIntegrable (gapWeight (shiftDensityBounds hh hk).1 hh) μ
  simpa only [meanGap,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const _) h0

theorem regularGapBound (hh : BoundedWeight h B) {s κ : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ κ) :
    meanGap (stdGaussian E) (timeOU s (shiftDensity κ h)) h ≤
      κ*(1+B) + meanGap (stdGaussian E) (timeOU s h) h := by
  have hg := (shiftDensityBounds hh hk).1
  exact (meanGapTri _ (timeOUBounded hg s) (timeOUBounded hh s) hh).trans
    (add_le_add ((timeOUGap hg hh hs).trans (shiftGapBound _ hh hk)) le_rfl)

end
end TrimmedKeyl487
