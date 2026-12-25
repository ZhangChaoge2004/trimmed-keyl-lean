import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → ℝ} {Y : Ξ → ℝ}

theorem boundedMomentSeries (hm : Measurable X) (hb : ∀ᵐ x ∂μ, X x ∈ Icc (0:ℝ) 1)
    (z : ℂ) :
    HasSum (fun n : ℕ => (z^n / n.factorial) * ((∫ x, (X x)^n ∂μ : ℝ) : ℂ))
      (complexMGF X μ z) := by
  let f := fun (n : ℕ) (x : Ω) => (z * (X x : ℂ))^n / n.factorial
  have he (n : ℕ) : (∫ x, f n x ∂μ) =
      (z^n / n.factorial) * ((∫ x, (X x)^n ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [f,mul_pow,Complex.ofReal_pow]; ring
  simp_rw [← he]
  refine hasSum_integral_of_dominated_convergence (F:=f)
    (fun n _ => ‖z‖^n/(n.factorial:ℝ)) ?_ ?_ ?_ (integrable_const _) ?_
  · intro n
    unfold f
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · intro n
    filter_upwards [hb] with x hx
    simp only [f,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hx.1,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by have := hx.1; positivity)
      (mul_le_of_le_one_right (norm_nonneg _) hx.2) n) (by positivity)
  · exact ae_of_all _ fun _ => NormedSpace.expSeries_div_summable ‖z‖
  · exact ae_of_all _ fun x => by
      change HasSum _ (Complex.exp _)
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _

end
end TrimmedKeyl487
