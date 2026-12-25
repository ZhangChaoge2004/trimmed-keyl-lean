import Papers.TrimmedKeyl487.PriorBound
import Papers.TrimmedKeyl487.PlaneKLBudget

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}
variable {Ω : Type} [MeasurableSpace Ω]

theorem recordedBarrier (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P)
    (K : Kernel (Outcome (2*s) n) Ω) [IsMarkovKernel K] {S : Set Ω} (hS : MeasurableSet S) :
    equalPriorSuccess (K ∘ₘ planeRecordLaw n s P) (K ∘ₘ planeRecordLaw n s (1-P)) S ≤
      1/2 + (n:ℝ)/(2*Real.sqrt ((2*s:ℕ):ℝ)) := by
  have : NeZero s := ⟨hs.ne'⟩
  have := planeRecordProbability hn hp
  have := planeRecordProbability hn (balancedComplement hp rfl)
  exact priorBound hS (processedKLBudget hn hs hp K)

end
end TrimmedKeyl487
