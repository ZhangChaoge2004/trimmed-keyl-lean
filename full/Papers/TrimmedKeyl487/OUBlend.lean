import Papers.TrimmedKeyl487.GaussianEntropy

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} {B a b : ℝ}

theorem stableOuMass (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∫ x, ouWeight μ a h x ∂μ) = ∫ x, h x ∂μ := by
  let c := Real.sqrt (1-a^2)
  have he : a^2 + c^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-a^2)]
    ring
  have ht : Measurable (mixInput (E:=E) a c) := (mixContinuous a c).measurable
  have hi := weightIntegrable (weightComp hh ht) (μ.prod μ)
  conv_rhs => rw [← hμ a c he]
  rw [integral_map ht.aemeasurable hh.meas.aestronglyMeasurable,integral_prod _ hi]
  rfl

theorem stableOuCompose (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hb : 0 ≤ b) (hv : b ≤ 1) :
    ouWeight μ a (ouWeight μ b h) = ouWeight μ (a*b) h := by
  funext x
  have h1 : 0 ≤ 1-a^2 := by nlinarith
  have h2 : 0 ≤ 1-b^2 := by nlinarith
  have ht := gaussShiftAdd hμ hh (mul_nonneg (sq_nonneg b) h1) h2 ((a*b) • x)
  rw [show b^2*(1-a^2)+(1-b^2) = 1-(a*b)^2 by ring] at ht
  unfold gaussShift at ht
  rw [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb] at ht
  simpa only [ouWeight,smul_add,smul_smul,mul_comm b a] using ht

theorem stableOuLimit (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂μ) = 1) :
    Tendsto (fun t : ℝ => weightEntropy μ (ouWeight μ (Real.exp (-t)) h)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => Real.exp (-t)^2 * weightEntropy μ h) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const (weightEntropy μ h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h0
    have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
    exact weightEntropyNonneg (ouBounded hh μ _) ((stableOuMass hμ hh (Real.exp_pos _).le hu).trans hm)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h0
    exact (ouContraction hμ hh hm (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0))).1

end
end TrimmedKeyl487
