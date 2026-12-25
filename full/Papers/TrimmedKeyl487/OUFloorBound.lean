import Papers.TrimmedKeyl487.OUFisherRate

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem shiftFisherBound (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) (hk : 0 < κ) :
    fisher (timeOU t (shiftDensity κ h)) ≤ (max B 1)^2 / t := by
  obtain ⟨hb,hf⟩ := shiftDensityBounds hh hk.le
  have hl := floorFisherRate hb (by positivity : 0 < κ/(1+κ)) hf (shiftDensityMass hh hm hk.le) ht
  rw [le_div_iff₀ ht,mul_comm]
  exact hl.trans (weightEntropyUpper hb _)

theorem timeOUShift (hh : BoundedWeight h B) (t κ : ℝ) :
    timeOU t (shiftDensity κ h) = shiftDensity κ (timeOU t h) := by
  funext x
  rw [timeOUFormula,shiftDensity,timeOUFormula]
  have hi := weightIntegrable (ouSectionBound hh t x) (stdGaussian E)
  unfold ouSection at hi
  unfold shiftDensity
  rw [integral_div,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]

end
end TrimmedKeyl487
