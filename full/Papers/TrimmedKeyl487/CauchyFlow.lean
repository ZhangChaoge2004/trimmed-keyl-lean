import Papers.TrimmedKeyl487.EntropyMoment
import Papers.TrimmedKeyl487.CauchyMoment
import Papers.TrimmedKeyl487.GUEExchange

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

def cauchyFlow (a b : ℝ) :=
  ((cauchyMeasure 0 1).prod (gaussianReal 0 1)).map (mixInput a b)

theorem flowNoMoment {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ Integrable (fun x => x) (cauchyFlow a b) := by
  intro h
  have hm : Measurable (mixInput (E := ℝ) a b) := (mixContinuous _ _).measurable
  have hi : Integrable (mixInput a b) ((cauchyMeasure 0 1).prod (gaussianReal 0 1)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp h
  obtain ⟨z,hz⟩ := hi.prod_left_ae.exists
  apply cauchyNoMoment
  convert (hz.sub (integrable_const (b*z))).const_mul a⁻¹ using 1
  funext x
  simp [mixInput,ha]

theorem flowKLTop {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    klDiv (cauchyFlow a b) (gaussianReal 0 1) = ⊤ := by
  have h : IsProbabilityMeasure (cauchyFlow a b) := by
    unfold cauchyFlow
    infer_instance
  by_contra hf
  exact flowNoMoment ha b (gaussianKLFirstMoment _ hf)

end
end TrimmedKeyl487
