import Papers.TrimmedKeyl487.PinskerEvent

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set Ω}

theorem pinskerAdvantage (hS : MeasurableSet S) (hf : klDiv μ ν ≠ ∞) :
    μ.real S - ν.real S ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  rcases le_or_gt (μ.real S) (ν.real S) with h|h
  · exact (sub_nonpos.mpr h).trans (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    linarith [pinskerEvent μ ν hS hf h]

def equalPriorSuccess (μ ν : Measure Ω) (S : Set Ω) : ℝ :=
  (μ.real S + ν.real Sᶜ)/2

theorem pinskerDecision (hS : MeasurableSet S) (hf : klDiv μ ν ≠ ∞) :
    equalPriorSuccess μ ν S ≤ 1/2 + Real.sqrt ((klDiv μ ν).toReal/2)/2 := by
  rw [equalPriorSuccess,probReal_compl_eq_one_sub hS]
  linarith [pinskerAdvantage hS hf]

end
end TrimmedKeyl487
