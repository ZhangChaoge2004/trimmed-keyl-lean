import Papers.TrimmedKeyl487.OUPathDelay

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

omit [BorelSpace E] in
theorem fisherNonnegative (hh : BoundedWeight h B) : 0 ≤ fisher h :=
  integral_nonneg fun x => div_nonneg (sq_nonneg _) (hh.lo x)

theorem floorIntegral (hh : BoundedWeight h B) (hc : 0 < c) (hf : ∀ x, c ≤ h x)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    IntegrableOn (fun s => fisher (timeOU s h)) (Ioi 0) ∧
      (∫ s in Ioi 0, fisher (timeOU s h)) = weightEntropy (stdGaussian E) h := by
  have hd := delayedDiff hh hc hf
  have hn (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) := fisherNonnegative (timeOUBounded hh s)
  have hr := pathRight hh
  have hl := delayedFar hh hm
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hr hd hn hl,?_⟩
  simpa only [negativeEntropyPath,timeOUZero,zero_sub,neg_neg] using
    integral_Ioi_of_hasDerivAt_of_nonneg hr hd hn hl

theorem shiftIntegral (hh : BoundedWeight h B) (hk : 0 < κ)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    IntegrableOn (fun s => fisher (timeOU s (shiftDensity κ h))) (Ioi 0) ∧
      (∫ s in Ioi 0, fisher (timeOU s (shiftDensity κ h))) =
        weightEntropy (stdGaussian E) (shiftDensity κ h) := by
  obtain ⟨hb,hf⟩ := shiftDensityBounds hh hk.le
  exact floorIntegral hb (by positivity : 0 < κ/(1+κ)) hf (shiftDensityMass hh hm hk.le)

end
end TrimmedKeyl487
