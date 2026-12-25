import Papers.TrimmedKeyl487.StrongPick
import Papers.TrimmedKeyl487.SeparatedEvents

open QIT MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
  [Nonempty I] [DecidableEq I] {m f r n d : ℕ} [NeZero m] [NeZero f]
  {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word m n))
  (t : f < m) (k : r ≤ f) (hr : 0 < r) {ε c : ℝ}

def strongAverage (K : (I → CMatrix (Fin m)) → Kernel (Record m n Y) (I → ℝ)) (ε : ℝ) :=
  ∫⁻ j, (K (assignedList ε j) ∘ₘ plantedRecords M t k hr j.2.2.1) (strongPicks ε j.1)
    ∂trialLaw I m f

theorem strongView (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ))
    [IsMarkovKernel K] (he : 0 < ε) (hs : ε ≤ 1/1024) :
    (plantedLaw I M t r (256*ε) ⊗ₘ Kernel.prodMkLeft I K) (strongEvent ε _ I) =
      strongAverage M t k hr K.sectL ε := by
  have hm : Measurable (fun p : I × (I → ℝ) => ((p.1,()),p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hh : MeasurableSet {p : I × (I → ℝ) | p.2 ∈ strongPicks ε p.1} :=
    hm (strongEventMeas ε Unit I)
  rw [← (trialExperiments I M t k hr he hs).1]
  exact viewPayoff (trialLaw I m f) (trialKernel M t k hr I) Prod.fst (assignedList ε)
    measurable_fst (assignedListMeas ε) K hh

def exactTrial (h : m ≤ d) (K : (I → CMatrix (Fin m)) → Kernel (Record m n Y) (I → ℝ))
    (ε c : ℝ) : Prop :=
  ∀ (q : Draw m f) (y : I → CMatrix (Fin m)), (∀ l, (y l).IsHermitian) →
    1-c ≤ (K y ∘ₘ plantedRecords M t k hr q.1).real
      (closeEstimates ε (fun l => trialValue k t h q (y l)))

omit [MeasurableSingletonClass I] in
theorem strongMean (h : m ≤ d)
    (K : (I → CMatrix (Fin m)) → Kernel (Record m n Y) (I → ℝ))
    (hK : ∀ y, IsMarkovKernel (K y)) (hc : 0 ≤ c) (hp : exactTrial M t k hr h K ε c) :
    (trialLaw I m f).real (signalTrials k t h I ε) - c ≤
      (strongAverage M t k hr K ε).toReal := by
  refine meanLower _ (signalTrialsMeas k t h ε) hc (fun _ => prob_le_one) fun j hj => ?_
  obtain ⟨hh,ho⟩ := outsideExcluded t k h hj.2
  refine (hp j.2.2 _ (hermTrialAssigned hh)).trans (measureReal_mono ?_)
  intro a ha
  refine strongPickCorrect ε ?_ (fun l hl => ?_) ha
  · rw [assignedList,update_self]
    exact hj.1
  · rw [assignedList,update_of_ne hl]
    exact ho l

end
end TrimmedKeyl487
