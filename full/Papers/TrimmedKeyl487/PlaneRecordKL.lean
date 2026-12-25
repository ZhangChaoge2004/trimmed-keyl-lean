import Papers.TrimmedKeyl487.KLSection

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem planeRecordKL (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeRecordLaw n s P) (planeRecordLaw n s (1-P)) =
      klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) := by
  have : NeZero s := ⟨hs.ne'⟩
  have := planeFlagProbability hn hp
  have := planeFlagProbability hn (balancedComplement hp rfl)
  exact klSection _ _ (measurableEmbedding_prodMk_left (rowLabel (2*s) n)).measurable
    measurable_snd (fun _ => rfl)

theorem planeRecordHarmonic (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeRecordLaw n s P) (planeRecordLaw n s (1-P)) =
      ENNReal.ofReal ((n:ℝ) * ∑ j ∈ Finset.range n, ((s:ℝ)+j)⁻¹) :=
  (planeRecordKL hn hs hp).trans (flagHarmonic hn hs hp)

end
end TrimmedKeyl487
