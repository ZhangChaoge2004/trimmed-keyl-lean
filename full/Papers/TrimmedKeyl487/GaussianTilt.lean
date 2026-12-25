import Papers.TrimmedKeyl487.GaussianLaplace

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def gaussianShiftWeight (v x : E) := Real.exp (⟪x,v⟫ - ‖v‖^2/2)

def gaussianTilt (v : E) :=
  (stdGaussian E).withDensity (fun x => ENNReal.ofReal (gaussianShiftWeight v x))

omit [FiniteDimensional ℝ E] in
theorem gaussianShiftMeas (v : E) : Measurable (gaussianShiftWeight v) := by
  unfold gaussianShiftWeight
  fun_prop

theorem gaussianTiltEval (v : E) (g : E → ℝ) :
    (∫ x, g x ∂gaussianTilt v) = ∫ x, gaussianShiftWeight v x * g x ∂stdGaussian E := by
  rw [gaussianTilt,integral_withDensity_eq_integral_toReal_smul
    (gaussianShiftMeas v).ennreal_ofReal (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [gaussianShiftWeight,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem gaussianTiltLaplace (v w : E) :
    (∫ x, Real.exp ⟪x,w⟫ ∂gaussianTilt v) = Real.exp (⟪v,w⟫ + ‖w‖^2/2) := by
  rw [gaussianTiltEval]
  simp_rw [gaussianShiftWeight,← Real.exp_add,sub_add_eq_add_sub,← inner_add_right,Real.exp_sub]
  rw [integral_div,standardLaplace,← Real.exp_sub,norm_add_sq_real]
  congr 1
  ring

theorem gaussianTiltProb (v : E) : IsProbabilityMeasure (gaussianTilt v) := by
  have he : (∫ x, (1:ℝ) ∂gaussianTilt v) = 1 := by
    simpa using gaussianTiltLaplace v (0:E)
  have hi : Integrable (fun _ => (1:ℝ)) (gaussianTilt v) := by
    by_contra hn
    exact one_ne_zero (he.symm.trans (integral_undef hn))
  constructor
  have hi' := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => zero_le_one)
  simpa [he] using hi'.symm

end
end TrimmedKeyl487
