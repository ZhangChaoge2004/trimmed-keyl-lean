import Papers.TrimmedKeyl487.TrialLaw

open QIT MeasureTheory Set ProbabilityTheory Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable (I : Type) [MeasurableSpace I] [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    [DecidableEq I] {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
    (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f) (hr : 0 < r)

theorem trialExperiments {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/1024) :
    viewLaw (trialLaw I m f) (trialKernel M t k hr I) Prod.fst (assignedList ε) =
      plantedLaw I M t r (256*ε) ∧
    viewLaw (trialLaw I m f) (trialKernel M t k hr I) Prod.fst (fun p => p.2.1) =
      independentLaw I M r := by
  obtain ⟨ha,hb,_⟩ := plantedScale he hs
  apply (bornExperiments M t k hr ha.le (hb.trans (by norm_num)) _ _).mpr
  intro D S T hd hS ht
  constructor
  · rw [trialRect M t k hr _ (assignedListMeas ε) hd hS ht]
    refine lintegral_congr fun i => lintegral_congr fun y => ?_
    have hT : MeasurableSet (update y i ⁻¹' T) := measurable_update y ht
    exact drawSubset M t k hr hS hT ε
  · rw [trialRect M t k hr _ measurable_snd.fst hd hS ht,queryBornMarginal M t k hr hS]
    have hy (y : I → CMatrix (Fin m)) :
        (∫⁻ q, T.indicator (fun _ => plantedRecords M t k hr q.1 S) y ∂drawLaw m f) =
          T.indicator (fun _ => recordPrior M r S) y := by
      by_cases hx : y ∈ T
      · simp only [indicator_of_mem hx,drawRecordAverage M t k hr hS]
      · simp only [indicator_of_notMem hx,lintegral_zero]
    dsimp only
    simp_rw [hy]
    rw [lintegral_indicator_const ht,setLIntegral_const,mul_comm]

end
end TrimmedKeyl487
