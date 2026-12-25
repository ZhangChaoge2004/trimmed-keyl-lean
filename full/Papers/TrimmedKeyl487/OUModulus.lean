import Papers.TrimmedKeyl487.OULimit

open MeasureTheory Set Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {h k : X → ℝ} {B ε C : ℝ} {φ : ℝ → ℝ}

theorem compactGapControl (hφ : Continuous φ) (B : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B,
      ‖φ x - φ y‖ ≤ ε + C*‖x-y‖ := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := B)).uniformContinuousOn_of_continuous
    hφ.continuousOn
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine ⟨2*|K|/δ,fun x hx y hy => ?_⟩
  rcases lt_or_ge ‖x-y‖ δ with hl|hl
  · have hf : ‖φ x - φ y‖ < ε := by
      simpa only [dist_eq_norm] using h x hx y hy (by rwa [dist_eq_norm])
    exact hf.le.trans (le_add_of_nonneg_right (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*|K|/δ)
  rw [div_mul_cancel₀ _ hd.ne'] at h1
  exact (norm_sub_le _ _).trans (by linarith [hK x hx,hK y hy,le_abs_self K])

theorem meanTestBound (hh : BoundedWeight h B) (hk : BoundedWeight k B)
    (hφ : Continuous φ) (hb : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B,
      ‖φ x - φ y‖ ≤ ε + C*‖x-y‖) :
    ‖(∫ x, φ (h x) ∂μ) - ∫ x, φ (k x) ∂μ‖ ≤ ε + C*meanGap μ h k := by
  have hi := weightComposeIntegrable hh μ hφ.continuousOn hφ.measurable
  have hj := weightComposeIntegrable hk μ hφ.continuousOn hφ.measurable
  have hd := weightIntegrable (gapWeight hh hk) μ
  have hp := (hd.const_mul C)
  rw [← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono (hi.sub hj).norm ((integrable_const ε).add hp)
    (fun x => hb _ ⟨hh.lo x,hh.hi x⟩ _ ⟨hk.lo x,hk.hi x⟩)
  simpa only [Pi.add_apply,Pi.sub_apply,integral_add (integrable_const ε) hp,
    integral_const_mul,integral_const,probReal_univ,one_smul,meanGap] using hm

theorem meanTestLimit {ι : Type*} {l : Filter ι} {k : ι → X → ℝ}
    (hh : BoundedWeight h B) (hk : ∀ᶠ i in l, BoundedWeight (k i) B)
    (hd : Tendsto (fun i => meanGap μ (k i) h) l (𝓝 0)) (hφ : Continuous φ) :
    Tendsto (fun i => ∫ x, φ (k i x) ∂μ) l (𝓝 (∫ x, φ (h x) ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C,hc⟩ := compactGapControl hφ B (half_pos he)
  have ht := (hd.const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at ht
  filter_upwards [hk,ht.eventually (gt_mem_nhds (half_lt_self he))] with i hi hu
  rw [dist_eq_norm]
  exact (meanTestBound hi hh hφ hc).trans_lt hu

end
end TrimmedKeyl487
