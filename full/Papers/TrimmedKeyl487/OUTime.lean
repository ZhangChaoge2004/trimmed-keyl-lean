import Papers.TrimmedKeyl487.OUBlend

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B s t : ℝ}

def timeOU (t : ℝ) (h : E → ℝ) := ouWeight (stdGaussian E) (Real.exp (-t)) h

omit [BorelSpace E] in
theorem timeOUFormula (t : ℝ) (h : E → ℝ) (x : E) :
    timeOU t h x =
      ∫ z, h (Real.exp (-t) • x + Real.sqrt (1-Real.exp (-2*t)) • z) ∂stdGaussian E := by
  rw [show -2*t = -t + -t by ring,Real.exp_add,← sq]
  rfl

omit [BorelSpace E] in
theorem timeOUZero (h : E → ℝ) : timeOU 0 h = h := by
  funext x
  simp [timeOU,ouWeight]

theorem timeOUBounded (hh : BoundedWeight h B) (t : ℝ) : BoundedWeight (timeOU t h) B :=
  ouBounded hh _ _

theorem timeOUMass (hh : BoundedWeight h B) (ht : 0 ≤ t) :
    (∫ x, timeOU t h x ∂stdGaussian E) = ∫ x, h x ∂stdGaussian E :=
  stableOuMass (fun a b he => mixStandard a b he) hh (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem timeOUAdd (hh : BoundedWeight h B) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    timeOU t (timeOU s h) = timeOU (t+s) h := by
  unfold timeOU
  rw [neg_add,Real.exp_add]
  exact stableOuCompose (fun a b he => mixStandard a b he) hh (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem boundedOUEndpoint (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    Tendsto (fun t => weightEntropy (stdGaussian E) (timeOU t h)) atTop (𝓝 0) :=
  stableOuLimit (fun a b he => mixStandard a b he) hh hm

end
end TrimmedKeyl487
