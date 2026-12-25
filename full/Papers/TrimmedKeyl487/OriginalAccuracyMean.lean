import Papers.TrimmedKeyl487.TrialAccuracyMean

open QIT MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
attribute [local instance 2000] Matrix.instMeasurableSpace

variable {a f R r n d : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {ε δ F : ℝ}

theorem originalAccuracyMean (E : GeneralPOVM Y (Word d n)) (t : f < 2*f) (k : R ≤ f)
    (hR : 0 < R) (hr : R ≤ r) (h : 2*f ≤ d) (hf : (↑(2*f):ℝ) ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ)
    (D : Kernel (Y × (Fin a → CMatrix (Fin d))) (Fin a → ℝ)) [IsMarkovKernel D]
    (hp : ∀ A, validList F A → listAccuracy E r ε ((1/65536)*δ) A (D.sectL A)) :
    let M := restrictPOVM h E
    let T := trialLaw (Fin a) (2*f) f
    let K := originalOnTrial n h D
    let P := trialKernel M t k hR (Fin a)
    ((viewLaw T P id (assignedList ε)).map (fun p => (p.1.1,p.2)) =
      plantedLaw (Fin a) M t R (256*ε)) ∧
    ((viewLaw T P id (fun p => p.2.1)).map (fun p => (p.1.1,p.2)) =
      independentLaw (Fin a) M R) ∧
    1-(1/65536)*δ ≤ trialSuccess M t k hR h K (assignedList ε) ε ∧
    1-(1/65536)*δ ≤ trialSuccess M t k hR h K (fun p => p.2.1) ε := by
  let M := restrictPOVM h E
  let K := originalOnTrial n h D
  have hK : IsMarkovKernel K := by unfold K originalOnTrial; infer_instance
  have hh : K.sectL = readOriginal n h D.sectL := by
    funext y
    ext z S _
    rfl
  have htrial : exactTrial M t k hR h K.sectL ε ((1/65536)*δ) := by
    rw [hh]
    exact readOriginalExact E t k hR hr h hf D.sectL hp
  obtain ⟨h₁,h₂⟩ := trialExperiments (Fin a) M t k hR he hs
  refine ⟨(trialViewForget M t k hR (assignedListMeas ε)).trans h₁,
    (trialViewForget M t k hR measurable_snd.fst).trans h₂,?_,?_⟩
  · exact trialSuccessBound M t k hR h he hs (by positivity) K htrial (assignedList ε)
      (assignedListMeas ε) fun _ hj => hermTrialAssigned hj
  · exact trialSuccessBound M t k hR h he hs (by positivity) K htrial (fun p => p.2.1)
      measurable_snd.fst fun _ hj => hj.2

end
end TrimmedKeyl487
