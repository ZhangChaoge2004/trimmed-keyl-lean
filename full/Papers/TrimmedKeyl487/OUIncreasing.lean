import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter
open scoped Topology
namespace TrimmedKeyl487

theorem increasingIntegralFinite {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (g n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] g n)
    (hm : ∀ᵐ x ∂μ, Monotone (fun n => g n x))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hb : ∀ n, (∫ x, g n x ∂μ) ≤ C) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hp : 0 ≤ᵐ[μ] f := by
    filter_upwards [hn 0,hm,ht] with x hx hy hz
    exact ge_of_tendsto' hz fun n => hx.trans (hy (Nat.zero_le n))
  have hl : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hi n).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [hm] with x h i j hij
      exact ENNReal.ofReal_le_ofReal (h hij)
    filter_upwards [ht] with x hx
    exact (ENNReal.continuous_ofReal.tendsto _).comp hx
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    refine le_of_tendsto' hl fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hf : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ht,
      (hasFiniteIntegral_iff_ofReal hp).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hf,integral_tendsto_of_tendsto_of_monotone hi hf hm ht⟩

end TrimmedKeyl487
