import Papers.TrimmedKeyl487.PlaneRecordKL

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem planeKLBudget (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeRecordLaw n s P) (planeRecordLaw n s (1-P)) ≤
      ENNReal.ofReal (2*(n:ℝ)^2/((2*s:ℕ):ℝ)) := by
  rw [planeRecordKL hn hs hp]
  exact flagKLDimension hn hs hp

theorem processedKLBudget {Ω : Type} [MeasurableSpace Ω] (hn : 0 < n) (hs : 0 < s)
    (hp : isPlane s P) (K : Kernel (Outcome (2*s) n) Ω) [IsMarkovKernel K] :
    klDiv (K ∘ₘ planeRecordLaw n s P) (K ∘ₘ planeRecordLaw n s (1-P)) ≤
      ENNReal.ofReal (2*(n:ℝ)^2/((2*s:ℕ):ℝ)) := by
  have : NeZero s := ⟨hs.ne'⟩
  have := planeRecordProbability hn hp
  have := planeRecordProbability hn (balancedComplement hp rfl)
  exact (klDiv_comp_right_le _ _ K).trans (planeKLBudget hn hs hp)

end
end TrimmedKeyl487
