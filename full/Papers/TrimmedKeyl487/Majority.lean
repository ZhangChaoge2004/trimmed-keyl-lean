import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
open scoped Classical
variable {Y : Type} [MeasurableSpace Y] {b : ℕ} {G : Set Y} {t δ : ℝ}

def goodRuns (G : Set Y) (y : Fin b → Y) : Finset (Fin b) :=
  Finset.univ.filter fun i => y i ∈ G

def trialFactor (G : Set Y) (t : ℝ) (z : Y) := if z ∈ G then t⁻¹ else t

omit [MeasurableSpace Y] in
theorem trialFactorProduct (y : Fin b → Y) (G : Set Y) (t : ℝ) :
    ∏ i, trialFactor G t (y i) =
      (t⁻¹)^(goodRuns G y).card * t^(b-(goodRuns G y).card) := by
  rw [← Finset.prod_mul_prod_compl (goodRuns G y)]
  have h1 : ∏ i ∈ goodRuns G y, trialFactor G t (y i) = ∏ _i ∈ goodRuns G y, t⁻¹ :=
    Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
  have h2 : ∏ i ∈ (goodRuns G y)ᶜ, trialFactor G t (y i) = ∏ _i ∈ (goodRuns G y)ᶜ, t :=
    Finset.prod_congr rfl fun i hi => ite_eq_right (fun h =>
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  rw [h1,h2,Finset.prod_const,Finset.prod_const,Finset.card_compl,Fintype.card_fin]

omit [MeasurableSpace Y] in
theorem trialFactorLarge (y : Fin b → Y) (ht : 1 ≤ t)
    (h : 2*(goodRuns G y).card ≤ b) : 1 ≤ ∏ i, trialFactor G t (y i) := by
  rw [trialFactorProduct,inv_pow,inv_mul_eq_div,one_le_div (pow_pos (by linarith : 0 < t) _)]
  exact pow_le_pow_right₀ ht (by omega)

theorem trialFactorMean (μ : Measure Y) [IsProbabilityMeasure μ] (hg : MeasurableSet G)
    (ht : 1 ≤ t) (hp : 1-δ ≤ μ.real G) :
    Integrable (trialFactor G t) μ ∧
    (∫ z, trialFactor G t z ∂μ) ≤ (1-δ)*t⁻¹ + δ*t := by
  have ht0 : 0 < t := by linarith
  have hi : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht).trans ht
  have hh : trialFactor G t =
      G.indicator (fun _ => t⁻¹) + Gᶜ.indicator (fun _ => t) := by
    funext z
    by_cases h : z ∈ G <;> simp [trialFactor,h]
  have h1 := (integrable_const (μ := μ) t⁻¹).indicator hg
  have h2 := (integrable_const (μ := μ) t).indicator hg.compl
  rw [hh]
  refine ⟨h1.add h2,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2,integral_indicator hg,integral_indicator hg.compl,
    setIntegral_const,setIntegral_const,probReal_compl_eq_one_sub hg,smul_eq_mul,smul_eq_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hi)]

end
end TrimmedKeyl487
