import Papers.TrimmedKeyl487.RecordedBarrier

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}
variable {Ω : Type} [MeasurableSpace Ω]

theorem reflectionBarrier (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P)
    (K : Kernel (Outcome (2*s) n) Bool) [IsMarkovKernel K] :
    ((K ∘ₘ planeRecordLaw n s P).real {true} +
      (K ∘ₘ planeRecordLaw n s (1-P)).real {false}) / 2 ≤
        1/2 + (n:ℝ)/(2*Real.sqrt ((2*s:ℕ):ℝ)) := by
  have h := recordedBarrier hn hs hp K (measurableSet_singleton true)
  have he : ({true} : Set Bool)ᶜ = {false} := by ext x; cases x <;> simp
  rwa [equalPriorSuccess,he] at h

end
end TrimmedKeyl487
