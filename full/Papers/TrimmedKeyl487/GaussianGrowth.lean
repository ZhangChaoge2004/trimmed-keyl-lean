import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem gaussianExpNorm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (a : ℝ) :
    Integrable (fun z => Real.exp (a*‖z‖)) (stdGaussian E) := by
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hi.const_mul (Real.exp (a^2/(4*c)))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < 4*c)]
  nlinarith [sq_nonneg (2*c*‖z‖-a)]

structure GrowthBound (g : E → ℝ) (B A : ℝ) : Prop where
  meas : Measurable g
  nonneg : 0 ≤ B
  bound : ∀ z, ‖g z‖ ≤ B * Real.exp (A*‖z‖)

variable {g : E → ℝ} {B A : ℝ}

omit [FiniteDimensional ℝ E] in
theorem growthTilt (hg : GrowthBound g B A) (v : E) :
    GrowthBound (fun z => g z * Real.exp ⟪z,v⟫) B (A+‖v‖) := by
  refine ⟨hg.meas.mul (by fun_prop),hg.nonneg,fun z => ?_⟩
  have h1 : ⟪z,v⟫ ≤ ‖v‖*‖z‖ := by
    rw [mul_comm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _),
    add_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul (hg.bound z) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
    (mul_nonneg hg.nonneg (Real.exp_pos _).le)

omit [FiniteDimensional ℝ E] in
theorem growthDirectional (hg : GrowthBound g B A) (u : E) :
    GrowthBound (fun z => g z * ⟪z,u⟫) (B*‖u‖) (A+1) := by
  refine ⟨hg.meas.mul (by fun_prop),mul_nonneg hg.nonneg (norm_nonneg _),fun z => ?_⟩
  have ht : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  rw [norm_mul,Real.norm_eq_abs ⟪z,u⟫,add_mul,one_mul,Real.exp_add]
  have he := (abs_real_inner_le_norm z u).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact (mul_le_mul (hg.bound z) he (abs_nonneg _) (mul_nonneg hg.nonneg
    (Real.exp_pos _).le)).trans_eq (by ring)

theorem growthIntegrable (hg : GrowthBound g B A) : Integrable g (stdGaussian E) :=
  ((gaussianExpNorm E A).const_mul B).mono' hg.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hg.bound)

end
end TrimmedKeyl487
