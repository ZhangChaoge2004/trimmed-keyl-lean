import Papers.TrimmedKeyl487.TiltedShares
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem densityDerivative {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 < g x) :
    (fun x => ((μ.withDensity (fun z => ENNReal.ofReal (f z))).rnDeriv
      (μ.withDensity (fun z => ENNReal.ofReal (g z))) x).toReal) =ᵐ[μ] fun x => f x / g x := by
  let ρ := μ.withDensity (fun z => ENNReal.ofReal (f z))
  have : SigmaFinite ρ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have hr := Measure.rnDeriv_withDensity_right ρ μ hg.ennreal_ofReal.aemeasurable
    (hg₀.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have he : ρ.rnDeriv μ =ᵐ[μ] fun z => ENNReal.ofReal (f z) :=
    Measure.rnDeriv_withDensity _ hf.ennreal_ofReal
  filter_upwards [hr,he,hf₀,hg₀] with x h₁ h₂ h₃ h₄
  change (ρ.rnDeriv _ x).toReal = _
  rw [h₁,h₂,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal h₄.le,
    ENNReal.toReal_ofReal h₃,inv_mul_eq_div]

end
end TrimmedKeyl487
