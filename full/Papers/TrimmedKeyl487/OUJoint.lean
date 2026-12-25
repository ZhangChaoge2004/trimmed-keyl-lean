import Papers.TrimmedKeyl487.OUReflection
import Papers.TrimmedKeyl487.OUTimePair

open MeasureTheory ProbabilityTheory Filter
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h g : E → ℝ} {B c D K M : ℝ}

def transportJoint (t : ℝ) (h g : E → ℝ) (p : E × E) :=
  g (ouPoint t p.1 p.2) * fderiv ℝ h p.1 p.2

def energyJoint (t : ℝ) (h g : E → ℝ) (p : E × E) :=
  fderiv ℝ g (ouPoint t p.1 p.2) (gradient h p.1)

theorem transportJointIntegrable (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (t : ℝ) :
    Integrable (transportJoint t h g) ((stdGaussian E).prod (stdGaussian E)) := by
  let μ := stdGaussian E
  have hi : Integrable (fun z => ‖z‖) μ := IsGaussian.integrable_id.norm
  have hc : Continuous (transportJoint t h g) :=
    (hg.smooth.continuous.comp (continuous_fst.comp (ouReflectionContinuous t))).mul
      (((hh.smooth.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd)
  refine ((hi.comp_snd μ).const_mul (K*D)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  change ‖transportJoint t h g p‖ ≤ K * D * ‖p.2‖
  have hk := hg.bound (ouPoint t p.1 p.2)
  rw [transportJoint,norm_mul,mul_assoc]
  exact mul_le_mul hk (((fderiv ℝ h p.1).le_opNorm p.2).trans
    (mul_le_mul_of_nonneg_right (hh.deriv p.1) (norm_nonneg _))) (norm_nonneg _)
    ((norm_nonneg _).trans hk)

theorem energyJointIntegrable (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (t : ℝ) :
    Integrable (energyJoint t h g) ((stdGaussian E).prod (stdGaussian E)) := by
  have hu : Continuous (gradient h) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hh.smooth.continuous_fderiv one_ne_zero)
  have hc : Continuous (energyJoint t h g) :=
    ((hg.smooth.continuous_fderiv one_ne_zero).comp
      (continuous_fst.comp (ouReflectionContinuous t))).clm_apply (hu.comp continuous_fst)
  refine Integrable.of_bound hc.aestronglyMeasurable (M*D)
    (Eventually.of_forall fun p => ?_)
  have hm := hg.deriv (ouPoint t p.1 p.2)
  have hd : ‖gradient h p.1‖ ≤ D := by
    rw [gradient,(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact hh.deriv _
  exact ((fderiv ℝ g (ouPoint t p.1 p.2)).le_opNorm _).trans
    (mul_le_mul hm hd (norm_nonneg _) ((norm_nonneg _).trans hm))

end
end TrimmedKeyl487
