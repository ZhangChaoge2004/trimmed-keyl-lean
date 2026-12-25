import Papers.TrimmedKeyl487.OUFisherChain
import Papers.TrimmedKeyl487.OscillatingNoise

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
namespace TrimmedKeyl487
noncomputable section

theorem ouRealLaw : stdGaussian ℝ = gaussianReal 0 1 := by
  let L := InnerProductSpace.toDual ℝ ℝ (1:ℝ)
  have he : ⇑L = id := by
    funext y
    simp [L,InnerProductSpace.toDual_apply_apply]
  calc
    _ = (stdGaussian ℝ).map L := by rw [he,Measure.map_id]
    _ = _ := by
      rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
      simp [L]

theorem ouRealPositive : 0 < stdGaussian ℝ (Ioi 0) := by
  rw [ouRealLaw]
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv : volume (Ioi (0:ℝ)) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
  exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne' hv

theorem ouGradientCounterexample :
    ∃ (h : ℝ → ℝ) (t : ℝ), ContDiff ℝ ∞ h ∧ (∫ x, h x ∂stdGaussian ℝ) = 1 ∧
      (∀ y, 1/3 ≤ h y ∧ h y ≤ 3) ∧ 0 < t ∧ ContDiff ℝ ∞ (timeOU t h) ∧
      0 < stdGaussian ℝ (Ioi 0) ∧
      ∀ x : ℝ, 0 ≤ x → ¬ Integrable (fun z => gradient h (ouPoint t x z)) (stdGaussian ℝ) := by
  have hh : BoundedWeight oscillatingDensity 3 :=
    ⟨oscillatingSmooth.continuous.measurable,fun y => le_trans (by norm_num) (oscillatingBound y).1,
      fun y => (oscillatingBound y).2⟩
  refine ⟨oscillatingDensity,oscillationTime,oscillatingSmooth,?_,oscillatingBound,oscillationTimePos,
    timeOUSmooth hh oscillationTimePos,ouRealPositive,?_⟩
  · rw [ouRealLaw]
    exact oscillatingNormalized
  intro x hx
  rw [ouRealLaw]
  exact oscillationNoiseNoMean hx

end
end TrimmedKeyl487
