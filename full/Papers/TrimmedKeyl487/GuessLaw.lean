import Papers.TrimmedKeyl487.GuessGrid
import Papers.TrimmedKeyl487.FixedList

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ} [NeZero m]

def guessLaw (m : ℕ) : Measure (Fin 1 → ℝ) :=
  (uniformOn (univ : Set (Fin m))).map gridRead

instance guessLawProb : IsProbabilityMeasure (guessLaw m) :=
  by unfold guessLaw; infer_instance

theorem guessLawSuccess {v : Fin 1 → ℝ} (hv : |v 0| ≤ 1) :
    1/(m:ℝ) ≤ (guessLaw m).real (closeEstimates (1/m) v) := by
  obtain ⟨j,hj⟩ := gridCovers (m:=m) (Nat.pos_of_ne_zero (NeZero.ne _)) hv
  rw [guessLaw,map_measureReal_apply (measurable_of_finite _) (closeEstimatesMeas _ _)]
  have hu : (uniformOn univ).real ({j} : Set (Fin m)) = 1/(m:ℝ) := by
    rw [measureReal_def,uniformOn_univ,Measure.count_singleton,ENNReal.toReal_div,
      ENNReal.toReal_one,ENNReal.toReal_natCast,Fintype.card_fin]
  refine hu.ge.trans (measureReal_mono (singleton_subset_iff.mpr ?_))
  intro i
  simpa only [Subsingleton.elim i 0] using hj i

end
end TrimmedKeyl487
