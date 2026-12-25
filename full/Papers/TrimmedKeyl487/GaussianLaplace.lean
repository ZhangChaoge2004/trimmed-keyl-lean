import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem standardLaplace (v : E) :
    (∫ x, Real.exp ⟪x,v⟫ ∂stdGaussian E) = Real.exp (‖v‖^2/2) := by
  let L := InnerProductSpace.toDual ℝ E v
  have he := congrFun (mgf_id_map (μ := stdGaussian E) L.continuous.aemeasurable) 1
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
    variance_dual_stdGaussian,mgf_id_gaussianReal] at he
  have hn : ‖L‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  rw [hn,Real.coe_toNNReal _ (sq_nonneg _)] at he
  simpa only [mgf,zero_mul,zero_add,one_pow,mul_one,one_mul,L,
    InnerProductSpace.toDual_apply_apply,real_inner_comm v] using he.symm

theorem translatedMGF (v w : E) (r : ℝ) :
    mgf (fun x => ⟪x+v,w⟫) (stdGaussian E) r =
      Real.exp (r*⟪v,w⟫ + ‖r • w‖^2/2) := by
  unfold mgf
  simp_rw [inner_add_left,mul_add,add_comm (r * ⟪_,w⟫) (r * ⟪v,w⟫),
    Real.exp_add,← real_inner_smul_right]
  rw [integral_const_mul,standardLaplace]

theorem translatedDomain (v w : E) :
    integrableExpSet (fun x => ⟪x+v,w⟫) (stdGaussian E) = Set.univ := by
  refine Set.eq_univ_of_forall fun r => ?_
  change Integrable (fun x => Real.exp (r * ⟪x+v,w⟫)) (stdGaussian E)
  by_contra hn
  exact (Real.exp_pos _).ne' ((translatedMGF v w r).symm.trans (integral_undef hn))

end
end TrimmedKeyl487
