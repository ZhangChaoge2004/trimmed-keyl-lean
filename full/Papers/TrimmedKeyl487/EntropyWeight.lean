import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {B : ℝ}

def entropyIntegrand (x : ℝ) := x * Real.log x

def weightEntropy (μ : Measure X) (h : X → ℝ) :=
  ∫ x, entropyIntegrand (h x) ∂μ

structure BoundedWeight (h : X → ℝ) (B : ℝ) : Prop where
  meas : Measurable h
  lo : ∀ x, 0 ≤ h x
  hi : ∀ x, h x ≤ B

def prodMean (ν : Measure Y) (H : X × Y → ℝ) := fun x => ∫ y, H (x,y) ∂ν

variable {h : X → ℝ} {H : X × Y → ℝ}

theorem weightComp (hh : BoundedWeight h B) {u : Y → X} (hu : Measurable u) :
    BoundedWeight (fun y => h (u y)) B :=
  ⟨hh.meas.comp hu,fun _ => hh.lo _,fun _ => hh.hi _⟩

theorem weightIntegrable (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable h μ :=
  Integrable.of_bound hh.meas.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hh.lo x)]
    exact hh.hi x)

theorem weightComposeIntegrable (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 B)) (hm : Measurable g) :
    Integrable (fun x => g (h x)) μ := by
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact Integrable.of_bound (hm.comp hh.meas).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hc _ ⟨hh.lo x,hh.hi x⟩)

theorem weightEntropyIntegrable (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => entropyIntegrand (h x)) μ :=
  weightComposeIntegrable hh μ Real.continuous_mul_log.continuousOn Real.continuous_mul_log.measurable

theorem weightSqIntegrable (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => h x ^ 2) μ :=
  weightComposeIntegrable hh μ (continuous_id.pow 2).continuousOn (continuous_id.pow 2).measurable

theorem weightMeanLe (hh : BoundedWeight h B) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ x, h x ∂μ) ≤ B := by
  simpa using integral_mono (weightIntegrable hh μ) (integrable_const B) hh.hi

theorem weightProdMean (hH : BoundedWeight H B) (ν : Measure Y) [IsProbabilityMeasure ν] :
    BoundedWeight (prodMean ν H) B := by
  refine ⟨hH.meas.stronglyMeasurable.integral_prod_right'.measurable,
    fun x => integral_nonneg (fun y => hH.lo (x,y)),fun x => ?_⟩
  exact weightMeanLe (weightComp hH (measurable_const.prodMk measurable_id)) ν

theorem weightEntropyUpper (hh : BoundedWeight h B) (μ : Measure X) [IsProbabilityMeasure μ] :
    weightEntropy μ h ≤ B^2 := by
  have hu (x : X) : entropyIntegrand (h x) ≤ B^2 := by
    have hl := hh.lo x
    have hr := hh.hi x
    have hs := Real.log_le_self hl
    unfold entropyIntegrand
    nlinarith
  simpa [weightEntropy] using integral_mono (weightEntropyIntegrable hh μ)
    (integrable_const (B^2)) hu

theorem weightEntropyNonneg (hh : BoundedWeight h B) {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : (∫ x, h x ∂μ) = 1) : 0 ≤ weightEntropy μ h := by
  have hi := weightIntegrable hh μ
  have hle := integral_mono (hi.sub (integrable_const (1:ℝ))) (weightEntropyIntegrable hh μ)
    (fun x => Real.self_sub_one_le_mul_log (hh.lo x))
  simpa [Pi.sub_apply,integral_sub hi (integrable_const (1:ℝ)),hm,weightEntropy] using hle

end
end TrimmedKeyl487
