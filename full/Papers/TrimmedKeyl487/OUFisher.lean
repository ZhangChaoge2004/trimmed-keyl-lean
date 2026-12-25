import Papers.TrimmedKeyl487.FisherJensen

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t : ℝ}

def fisherPoint (h : E → ℝ) (x : E) := ‖fderiv ℝ h x‖^2 / h x

def fisher (h : E → ℝ) := ∫ x, fisherPoint h x ∂stdGaussian E

omit [BorelSpace E] in
theorem fisherGradient (h : E → ℝ) :
    fisher h = ∫ x, ‖gradient h x‖^2 / h x ∂stdGaussian E := by
  simp only [gradient,(InnerProductSpace.toDual ℝ E).symm.norm_map,fisher,fisherPoint]

theorem fisherBound (hh : PositiveC1 h B c D) :
    BoundedWeight (fisherPoint h) (D^2/c) :=
  boundedScore hh.bounded hh.pos hh.floor (hh.smooth.continuous_fderiv one_ne_zero).stronglyMeasurable
    hh.deriv

theorem ouFisherPoint (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    fisherPoint (timeOU t h) x ≤ Real.exp (-2*t) * timeOU t (fisherPoint h) x := by
  have hw := ouSectionBound hh.bounded t x
  have hg := (hh.smooth.continuous_fderiv one_ne_zero).comp (ouPointContinuous t x)
  have hs := weightedSquareMean hw hh.pos (fun z => hh.floor (ouPoint t x z))
    hg.stronglyMeasurable (fun z => hh.deriv (ouPoint t x z)) (stdGaussian E)
  have he : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  rw [fisherPoint,ouDerivCommute hh,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    he,timeOUFormula,timeOUFormula,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem fisherContraction (hh : PositiveC1 h B c D) (ht : 0 ≤ t) :
    fisher (timeOU t h) ≤ Real.exp (-2*t) * fisher h := by
  rcases ht.eq_or_lt with h0|hp
  · simp [← h0,timeOUZero]
  have hi := weightIntegrable (fisherBound (evolvedPositiveC1 hh hp)) (stdGaussian E)
  have hj := weightIntegrable (timeOUBounded (fisherBound hh) t) (stdGaussian E)
  have hm := integral_mono hi (hj.const_mul (Real.exp (-2*t))) (ouFisherPoint hh t)
  rw [integral_const_mul,timeOUMass (fisherBound hh) ht] at hm
  exact hm

end
end TrimmedKeyl487
