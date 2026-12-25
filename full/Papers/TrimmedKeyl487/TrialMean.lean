import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {J : Type} [MeasurableSpace J] (μ : Measure J) [IsProbabilityMeasure μ]
    {G B : Set J} {u : J → ℝ≥0∞} {c : ℝ}

theorem meanLower (hg : MeasurableSet G) (hc : 0 ≤ c) (hu : ∀ j, u j ≤ 1)
    (h : ∀ j ∈ G, 1-c ≤ (u j).toReal) :
    μ.real G - c ≤ (∫⁻ j, u j ∂μ).toReal := by
  have hf (j : J) : u j ≠ ∞ := (lt_of_le_of_lt (hu j) ENNReal.one_lt_top).ne
  have ht : (∫⁻ j, u j ∂μ) ≠ ∞ := by
    apply ne_of_lt
    exact (lintegral_mono (g := fun _ => 1) hu).trans_lt (by simp)
  have hp : (∫⁻ j, G.indicator 1 j ∂μ) ≤ ∫⁻ j, u j + ENNReal.ofReal c ∂μ := by
    refine lintegral_mono fun j => ?_
    by_cases hj : j ∈ G
    · rw [indicator_of_mem hj,Pi.one_apply,
        ← ENNReal.toReal_le_toReal ENNReal.one_ne_top
          (ENNReal.add_ne_top.mpr ⟨hf j,ENNReal.ofReal_ne_top⟩),
        ENNReal.toReal_one,ENNReal.toReal_add (hf j) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc]
      linarith [h j hj]
    · rw [indicator_of_notMem hj]
      exact bot_le
  rw [lintegral_indicator_one hg,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one] at hp
  have hx := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht,ENNReal.ofReal_ne_top⟩) hp
  rwa [ENNReal.toReal_add ht ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc,
    ← sub_le_iff_le_add] at hx

theorem meanUpper (hb : MeasurableSet B) (hc : 0 ≤ c) (hu : ∀ j, u j ≤ 1)
    (h : ∀ j ∉ B, (u j).toReal ≤ c) :
    (∫⁻ j, u j ∂μ).toReal ≤ μ.real B + c := by
  have hp : (∫⁻ j, u j ∂μ) ≤ ∫⁻ j, B.indicator 1 j + ENNReal.ofReal c ∂μ := by
    refine lintegral_mono fun j => ?_
    by_cases hj : j ∈ B
    · rw [indicator_of_mem hj,Pi.one_apply]
      exact (hu j).trans le_self_add
    · rw [indicator_of_notMem hj,zero_add]
      have hf : u j ≠ ∞ := (lt_of_le_of_lt (hu j) ENNReal.one_lt_top).ne
      exact (ENNReal.ofReal_toReal hf).symm.trans_le (ENNReal.ofReal_le_ofReal (h j hj))
  rw [lintegral_add_right _ measurable_const,lintegral_indicator_one hb,
    lintegral_const,measure_univ,mul_one] at hp
  have hx := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B,ENNReal.ofReal_ne_top⟩) hp
  rwa [ENNReal.toReal_add (measure_ne_top μ B) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc] at hx

end
end TrimmedKeyl487
