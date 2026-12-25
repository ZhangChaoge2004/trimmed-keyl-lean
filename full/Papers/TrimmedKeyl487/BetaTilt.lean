import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

def betaRatio (a b t u : ℝ) := beta (a+t) (b+u) / beta a b

def betaWeight (t u x : ℝ) := x ^ t * (1-x) ^ u

theorem betaWeightMeas (t u : ℝ) : Measurable (betaWeight t u) := by
  unfold betaWeight
  fun_prop

theorem betaInterior (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo (0:ℝ) 1 := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure,ae_withDensity_iff hm]
  exact ae_of_all _ fun x hx => ⟨lt_of_not_ge (fun h => hx (betaPDF_eq_zero_of_nonpos h)),
    lt_of_not_ge (fun h => hx (betaPDF_eq_zero_of_one_le h))⟩

theorem betaRatioPos (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b+u) :
    0 < betaRatio a b t u := div_pos (beta_pos ht hu) (beta_pos ha hb)

theorem betaTiltDensity (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b+u)
    (x : ℝ) : betaPDF a b x * ENNReal.ofReal (betaWeight t u x) =
      ENNReal.ofReal (betaRatio a b t u) * betaPDF (a+t) (b+u) x := by
  by_cases hx : 0 < x ∧ x < 1
  · rw [betaPDF_of_pos_lt_one hx.1 hx.2,betaPDF_of_pos_lt_one hx.1 hx.2,
      ← ENNReal.ofReal_mul (by
        have := beta_pos ha hb
        have := hx.1
        have := sub_pos.mpr hx.2
        positivity),← ENNReal.ofReal_mul (betaRatioPos ha hb ht hu).le]
    have hq := beta_pos ht hu
    have hr := beta_pos ha hb
    rw [betaRatio,betaWeight,show a+t-1=a-1+t by ring,show b+u-1=b-1+u by ring,
      Real.rpow_add hx.1,Real.rpow_add (sub_pos.mpr hx.2)]
    congr 1
    field_simp
  · simp [betaPDF,betaPDFReal,hx]

theorem betaTilt (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b+u) :
    (betaMeasure a b).withDensity (fun x => ENNReal.ofReal (betaWeight t u x)) =
      ENNReal.ofReal (betaRatio a b t u) • betaMeasure (a+t) (b+u) := by
  have hm (a b : ℝ) : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure,betaMeasure,← withDensity_mul _ (hm a b) (betaWeightMeas t u).ennreal_ofReal,
    ← withDensity_smul _ (hm (a+t) (b+u))]
  exact withDensity_congr_ae (ae_of_all _ (betaTiltDensity ha hb ht hu))

end
end TrimmedKeyl487
