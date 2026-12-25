import Papers.TrimmedKeyl487.BinaryPinsker
import Papers.TrimmedKeyl487.BinaryTrial

open Set MeasureTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem pinskerEvent {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set Ω} (hS : MeasurableSet S)
    (hf : klDiv μ ν ≠ ∞) (hp : ν.real S < μ.real S) :
    2 * (μ.real S - ν.real S)^2 ≤ (klDiv μ ν).toReal := by
  have hu : μ.real S ≤ 1 := measureReal_le_one
  obtain ⟨hq,he⟩ := binaryOfFiniteEvent μ ν hS hf
    (measureReal_nonneg.trans_lt hp) (hp.trans_le hu)
  exact (binaryPinsker hq hp hu).trans he

end
end TrimmedKeyl487
