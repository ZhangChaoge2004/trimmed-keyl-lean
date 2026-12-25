import Papers.TrimmedKeyl487.OUJoint

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h g : E → ℝ} {B c D K M t : ℝ}

def ouEnergy (t : ℝ) (h g : E → ℝ) (x : E) :=
  ∫ z, fderiv ℝ g x (gradient h (ouPoint t x z)) ∂stdGaussian E

theorem transportReflect (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (ht : 0 ≤ t) :
    (∫ x, ouTransport t h g x ∂stdGaussian E) =
      ∫ x, ∫ z, transportJoint t h g (x,z) ∂stdGaussian E ∂stdGaussian E := by
  have he := ouReflectionIntegral ht (transportJointIntegrable hh hg t)
  simpa only [transportJoint,ouReflectedFirst ht,ouTransport] using he

theorem energyReflect (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (ht : 0 ≤ t) :
    (∫ x, ouEnergy t h g x ∂stdGaussian E) =
      ∫ x, ∫ z, energyJoint t h g (x,z) ∂stdGaussian E ∂stdGaussian E := by
  have he := ouReflectionIntegral ht (energyJointIntegrable hh hg t)
  simpa only [energyJoint,ouReflectedFirst ht,ouEnergy] using he

theorem ouExchangeIntegral (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (ht : 0 ≤ t) :
    (∫ x, ouTransport t h g x ∂stdGaussian E) =
      Real.sqrt (1-Real.exp (-2*t)) * ∫ x, ouEnergy t h g x ∂stdGaussian E := by
  rw [transportReflect hh hg ht,energyReflect hh hg ht,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => steinPoint hg t x h)

end
end TrimmedKeyl487
