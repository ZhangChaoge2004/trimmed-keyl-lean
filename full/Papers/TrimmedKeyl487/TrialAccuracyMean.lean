import Papers.TrimmedKeyl487.StrongWitness

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance 2000] Matrix.instMeasurableSpace

variable {I : Type} [Fintype I] [MeasurableSpace I] [Nonempty I]
    {m f d r n : ℕ} [NeZero m] [NeZero f] {ε c : ℝ}
    {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word m n))
    (t : f < m) (k : r ≤ f) (hr : 0 < r) (h : m ≤ d)

def trialAccurate (L : Trial I m f → I → CMatrix (Fin m)) (ε : ℝ) :=
  {p : Trial I m f × (I → ℝ) |
    p.2 ∈ closeEstimates ε (fun i => trialValue k t h p.1.2.2 (L p.1 i))}

omit [Nonempty I] [NeZero f] in
theorem trialAccurateMeas {L : Trial I m f → I → CMatrix (Fin m)} (hl : Measurable L)
    (ε : ℝ) : MeasurableSet (trialAccurate t k h L ε) := by
  change MeasurableSet {p : Trial I m f × (I → ℝ) |
    ∀ i, |p.2 i - trialValue k t h p.1.2.2 (L p.1 i)| ≤ ε}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact continuous_abs.measurable.comp (((measurable_pi_apply i).comp measurable_snd).sub
    ((trialValueMeas k t h).comp ((((measurable_pi_apply i).comp hl).comp measurable_fst).prodMk
      measurable_fst.snd.snd)))

theorem trialAccuracyMean (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (K : (I → CMatrix (Fin m)) → Kernel (Record m n Y) (I → ℝ))
    (hK : ∀ y, IsMarkovKernel (K y)) (hp : exactTrial M t k hr h K ε c)
    (L : Trial I m f → I → CMatrix (Fin m))
    (hy : ∀ j ∈ hermTrial I m f ε, ∀ i, (L j i).IsHermitian) :
    1-c ≤ (∫⁻ j, (K (L j) ∘ₘ plantedRecords M t k hr j.2.2.1)
      (closeEstimates ε (fun i => trialValue k t h j.2.2 (L j i))) ∂trialLaw I m f).toReal := by
  have hg : MeasurableSet (hermTrial I m f ε) := hermTrialMeas ε
  have ht : (trialLaw I m f) (hermTrial I m f ε) = 1 :=
    (mem_ae_iff_prob_eq_one hg).mp (hermTrialAE he hs)
  have ho : (trialLaw I m f).real (hermTrial I m f ε) = 1 := by
    rw [measureReal_def,ht,ENNReal.toReal_one]
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => x-c) ho.symm)) ?_
  exact meanLower _ hg hc (fun _ => prob_le_one) fun j hj => hp j.2.2 (L j) (hy j hj)

def trialSuccess (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ))
    (L : Trial I m f → I → CMatrix (Fin m)) (ε : ℝ) :=
  ((viewLaw (trialLaw I m f) (trialKernel M t k hr I) id L) ⊗ₘ
    Kernel.prodMkLeft (Trial I m f) K).real
      ((fun p => (p.1.1,p.2)) ⁻¹' trialAccurate t k h L ε)

theorem trialSuccessBound (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ))
    [IsMarkovKernel K] (hp : exactTrial M t k hr h K.sectL ε c)
    (L : Trial I m f → I → CMatrix (Fin m)) (hl : Measurable L)
    (hy : ∀ j ∈ hermTrial I m f ε, ∀ i, (L j i).IsHermitian) :
    1-c ≤ trialSuccess M t k hr h K L ε := by
  rw [trialSuccess,measureReal_def,viewPayoff (trialLaw I m f) (trialKernel M t k hr I)
    id L measurable_id hl K (trialAccurateMeas t k h hl ε)]
  exact trialAccuracyMean M t k hr h he hs hc K.sectL (fun _ => inferInstance) hp L hy

omit [Nonempty I] in
theorem trialViewForget {L : Trial I m f → I → CMatrix (Fin m)} (hl : Measurable L) :
    (viewLaw (trialLaw I m f) (trialKernel M t k hr I) id L).map
      (fun p => (p.1.1,p.2)) =
      viewLaw (trialLaw I m f) (trialKernel M t k hr I) Prod.fst L := by
  unfold viewLaw
  rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
    (recordViewMeas id L measurable_id hl)]
  rfl

end
end TrimmedKeyl487
