import Papers.TrimmedKeyl487.OUModulus

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B : ℝ}

theorem regularBoundEventually (hh : BoundedWeight h B) :
    ∀ᶠ p in ouRightPair, BoundedWeight (ouRegular h p) (max B 1) := by
  filter_upwards [ouRightPairSecond.eventually self_mem_nhdsWithin] with p hp
  exact timeOUBounded (shiftDensityBounds hh hp).1 p.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouEnlargeWeight (hh : BoundedWeight h B) : BoundedWeight h (max B 1) :=
  ⟨hh.meas,hh.lo,fun x => (hh.hi x).trans (le_max_left _ _)⟩

theorem regularEntropyLimit (hh : BoundedWeight h B) :
    Tendsto (fun p => weightEntropy (stdGaussian E) (ouRegular h p)) ouRightPair
      (𝓝 (weightEntropy (stdGaussian E) h)) :=
  meanTestLimit (ouEnlargeWeight hh) (regularBoundEventually hh) (regularL1 hh)
    Real.continuous_mul_log

theorem regularAfterEntropyLimit (hh : BoundedWeight h B) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun p => weightEntropy (stdGaussian E) (timeOU t (ouRegular h p))) ouRightPair
      (𝓝 (weightEntropy (stdGaussian E) (timeOU t h))) :=
  meanTestLimit (timeOUBounded (ouEnlargeWeight hh) t)
    ((regularBoundEventually hh).mono fun _ hb => timeOUBounded hb t)
    (regularAfterL1 hh ht) Real.continuous_mul_log

theorem regularSecondLimit (hh : BoundedWeight h B) :
    Tendsto (fun p => ∫ x, (ouRegular h p x)^2 ∂stdGaussian E) ouRightPair
      (𝓝 (∫ x, h x^2 ∂stdGaussian E)) :=
  meanTestLimit (ouEnlargeWeight hh) (regularBoundEventually hh) (regularL1 hh)
    (continuous_id.pow 2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem secondAtLeastOne (hh : BoundedWeight h B) {μ : Measure E} [IsProbabilityMeasure μ]
    (hm : (∫ x, h x ∂μ) = 1) : 1 ≤ ∫ x, h x^2 ∂μ := by
  have hi := weightIntegrable hh μ
  have hj := weightSqIntegrable hh μ
  have hf := integral_mono (hi.add hi) (hj.add (integrable_const (1:ℝ)))
    (fun x => show h x + h x ≤ h x^2 + 1 by nlinarith [sq_nonneg (h x-1)])
  simp only [Pi.add_apply,integral_add hi hi,integral_add hj (integrable_const (1:ℝ)),
    integral_const,probReal_univ,one_smul,hm] at hf
  linarith

theorem regularLogLimit (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    Tendsto (fun p => Real.log (∫ x, (ouRegular h p x)^2 ∂stdGaussian E)) ouRightPair
      (𝓝 (Real.log (∫ x, h x^2 ∂stdGaussian E))) :=
  (regularSecondLimit hh).log (zero_lt_one.trans_le (secondAtLeastOne hh hm)).ne'

end
end TrimmedKeyl487
