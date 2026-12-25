import Papers.TrimmedKeyl487.FlagKLBound
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem klSection {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} {g : Ξ → Ω} (hf : Measurable f) (hg : Measurable g)
    (h : Function.LeftInverse g f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν hf)
  have hc := klDiv_map_le (μ.map f) (ν.map f) hg
  rwa [Measure.map_map hg hf,Measure.map_map hg hf,h.comp_eq_id,
    Measure.map_id,Measure.map_id] at hc

end
end TrimmedKeyl487
