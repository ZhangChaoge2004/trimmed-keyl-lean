import Papers.TrimmedKeyl487.BalancedBeta
import Papers.TrimmedKeyl487.ComplementRecord

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem mapDensityAlong {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hm : Measurable X) {w : ℝ → ℝ} (hw : Measurable w) :
    (μ.withDensity (fun x => ENNReal.ofReal (w (X x)))).map X =
      (μ.map X).withDensity (fun t => ENNReal.ofReal (w t)) := by
  ext S hs
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    setLIntegral_map hs hw.ennreal_ofReal hm]

theorem scaleDensityReal {μ : Measure ℝ} {w : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    μ.withDensity (fun x => ENNReal.ofReal (c * w x)) =
      ENNReal.ofReal c • μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc]
  rfl

end
end TrimmedKeyl487
