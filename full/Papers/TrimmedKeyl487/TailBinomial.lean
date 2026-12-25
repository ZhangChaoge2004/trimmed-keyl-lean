import Papers.TrimmedKeyl487.ExcitationTail
import Mathlib.Probability.Distributions.Binomial

open QIT ProbabilityTheory MeasureTheory
open scoped unitInterval
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem tailBinomial (v : PureVector (Option α)) (p : I) (hp : ‖v.amp none‖^2 = 1-p.val)
    (n h : ℕ) : excitationTail v n h = (binomial n p).real (Set.Ici (h+1)) := by
  have hset : Set.Ici (h+1) = (↑(Finset.range (h+1)) : Set ℕ)ᶜ := by
    ext j
    simp
  rw [tailComplement,hset,measureReal_compl (Finset.measurableSet _),
    ← sum_measureReal_singleton]
  simp only [excitationBinomial v hp,binomial_real_singleton,probReal_univ]

end
end TrimmedKeyl487
