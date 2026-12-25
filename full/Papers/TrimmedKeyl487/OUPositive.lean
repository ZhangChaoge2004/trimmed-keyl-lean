import Papers.TrimmedKeyl487.OUSmooth
import Mathlib.Analysis.Calculus.Gradient.Basic

open MeasureTheory ProbabilityTheory
open scoped ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t : ℝ}

structure PositiveC1 (h : E → ℝ) (B c D : ℝ) : Prop where
  bounded : BoundedWeight h B
  pos : 0 < c
  floor : ∀ x, c ≤ h x
  smooth : ContDiff ℝ 1 h
  deriv : ∀ x, ‖fderiv ℝ h x‖ ≤ D

def ouGradBound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] (t B : ℝ) :=
  ‖ouRatio t‖ * (B * ∫ z, ‖z‖ ∂stdGaussian E)

theorem regularPositiveC1 (hh : BoundedWeight h B) {s κ : ℝ} (hs : 0 < s) (hk : 0 < κ) :
    PositiveC1 (ouRegular h (s,κ)) (max B 1) (κ/(1+κ)) (ouGradBound E s (max B 1)) := by
  obtain ⟨hu,hl⟩ := shiftDensityBounds hh hk.le
  obtain ⟨hd,hg⟩ := regularSmooth hh hs hk
  exact ⟨timeOUBounded hu s,by positivity,timeOUFloor hu hl s,hd.of_le (by simp),hg⟩

theorem evolvedPositiveC1 (hh : PositiveC1 h B c D) (ht : 0 < t) :
    PositiveC1 (timeOU t h) B c (ouGradBound E t B) :=
  ⟨timeOUBounded hh.bounded t,hh.pos,timeOUFloor hh.bounded hh.floor t,
    (timeOUSmooth hh.bounded ht).of_le (by simp),timeOUDiffBound hh.bounded ht⟩

def ouPoint (t : ℝ) (x z : E) :=
  Real.exp (-t) • x + Real.sqrt (1-Real.exp (-2*t)) • z

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem ouPointContinuous (t : ℝ) (x : E) : Continuous (ouPoint t x) :=
  continuous_const.add (continuous_id.const_smul _)

theorem ouDerivIntegrable (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    Integrable (fun z => fderiv ℝ h (ouPoint t x z)) (stdGaussian E) :=
  Integrable.of_bound ((hh.smooth.continuous_fderiv one_ne_zero).comp
    (ouPointContinuous t x)).aestronglyMeasurable D (Filter.Eventually.of_forall fun _ => hh.deriv _)

end
end TrimmedKeyl487
