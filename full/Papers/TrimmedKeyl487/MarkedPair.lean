import Papers.TrimmedKeyl487.EntropyWeight
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    {I : Type} [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
    (ν : Measure A) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

def jointRef (I : Type) [MeasurableSpace I] [Fintype I] (ν : Measure A) (μ : Measure X) :
    Measure (I × A × (I → X)) :=
  (uniformOn univ).prod (ν.prod (Measure.pi (fun _ : I => μ)))

omit [MeasurableSingletonClass I] in
theorem jointRefProb [Nonempty I] : IsProbabilityMeasure (jointRef I ν μ) := by
  unfold jointRef
  infer_instance

attribute [instance] jointRefProb

def markedPair (p : I × A × (I → X)) : A × X := (p.2.1,p.2.2 p.1)

theorem markedMeas : Measurable (markedPair (I := I) (A := A) (X := X)) := by
  apply measurable_from_prod_countable_right
  intro i
  exact measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem evalMean (i : I) {u : X → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ y : I → X, u (y i) ∂Measure.pi (fun _ => μ)) = ∫⁻ x, u x ∂μ := by
  have h := measurePreserving_eval (fun _ : I => μ) i
  exact (lintegral_map hu h.measurable).symm.trans (by rw [h.map_eq])

theorem markedMean [Nonempty I] {g : A × X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (markedPair p) ∂jointRef I ν μ) = ∫⁻ a, ∫⁻ x, g (a,x) ∂μ ∂ν := by
  have hm : Measurable (fun p : I × A × (I → X) => g (markedPair p)) := hg.comp markedMeas
  unfold jointRef
  rw [lintegral_prod _ hm.aemeasurable]
  have he (i : I) :
      (∫⁻ p : A × (I → X), g (markedPair (i,p)) ∂ν.prod (Measure.pi (fun _ => μ))) =
      ∫⁻ a, ∫⁻ x, g (a,x) ∂μ ∂ν := by
    have hi : Measurable (fun p : A × (I → X) => g (markedPair (i,p))) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hi.aemeasurable]
    exact lintegral_congr fun a => evalMean μ i (u := fun x => g (a,x))
      (hg.comp (measurable_const.prodMk measurable_id))
  simp only [he,lintegral_const,measure_univ,mul_one]

end
end TrimmedKeyl487
