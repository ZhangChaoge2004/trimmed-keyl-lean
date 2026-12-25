import Papers.TrimmedKeyl487.OUGradient

open MeasureTheory ProbabilityTheory Filter
namespace TrimmedKeyl487
noncomputable section
variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {w : X → ℝ} {g : X → V}
  {B c D : ℝ}

omit [NormedSpace ℝ V] in
theorem boundedScore (hw : BoundedWeight w B) (hc : 0 < c) (hl : ∀ x, c ≤ w x)
    (hg : StronglyMeasurable g) (hd : ∀ x, ‖g x‖ ≤ D) :
    BoundedWeight (fun x => ‖g x‖^2 / w x) (D^2 / c) := by
  refine ⟨(hg.norm.measurable.pow_const _).div hw.meas,
    fun x => div_nonneg (sq_nonneg _) (hw.lo _),fun x => ?_⟩
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2)
    (hw.lo _)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hc (hl x))

theorem weightedSquareMean (hw : BoundedWeight w B) (hc : 0 < c) (hl : ∀ x, c ≤ w x)
    (hg : StronglyMeasurable g) (hd : ∀ x, ‖g x‖ ≤ D) (μ : Measure X) [IsProbabilityMeasure μ] :
    ‖∫ x, g x ∂μ‖^2 / (∫ x, w x ∂μ) ≤ ∫ x, ‖g x‖^2 / w x ∂μ := by
  let m := ∫ x, w x ∂μ
  let n := ∫ x, ‖g x‖ ∂μ
  have hi := weightIntegrable hw μ
  have hj : Integrable (fun x => ‖g x‖) μ :=
    (Integrable.of_bound hg.aestronglyMeasurable D (Eventually.of_forall hd)).norm
  have hk := weightIntegrable (boundedScore hw hc hl hg hd) μ
  have hm : 0 < m := hc.trans_le (by
    simpa only [integral_const,probReal_univ,one_smul,m] using
      integral_mono (integrable_const c) hi hl)
  let r := n / m
  have hh (x : X) : 2*r * ‖g x‖ - r^2 * w x ≤ ‖g x‖^2 / w x := by
    rw [le_div_iff₀ (hc.trans_le (hl x))]
    nlinarith [sq_nonneg (‖g x‖ - r * w x)]
  have hu := integral_mono ((hj.const_mul (2*r)).sub (hi.const_mul (r^2))) hk hh
  simp only [Pi.sub_apply,integral_sub (hj.const_mul (2*r)) (hi.const_mul (r^2)),
    integral_const_mul] at hu
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm _) 2) hm.le).trans ?_
  refine le_trans (le_of_eq ?_) hu
  change n^2/m = 2*r*n-r^2*m
  unfold r
  field_simp
  ring

end
end TrimmedKeyl487
