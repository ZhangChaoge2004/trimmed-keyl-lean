import Papers.TrimmedKeyl487.TrialExperiments
import Papers.TrimmedKeyl487.ThresholdTest
import Papers.TrimmedKeyl487.PaddedKernel

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
  {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]

theorem pickPairMeas (ε : ℝ) : MeasurableSet {p : I × (I → ℝ) | p.2 ∈ picks ε p.1} := by
  have hm : Measurable (fun p : I × (I → ℝ) => ((p.1,()),p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact hm (pickEventMeas ε Unit I)

omit [Fintype I] [MeasurableSingletonClass I] in
theorem ignoreIndex {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (U : Measure I) [IsProbabilityMeasure U] (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A B) [IsMarkovKernel K] {S : Set B} (hs : MeasurableSet S) :
    ((U.prod ν) ⊗ₘ Kernel.prodMkLeft I K) (Prod.snd ⁻¹' S) =
      (ν ⊗ₘ K) (Prod.snd ⁻¹' S) := by
  rw [unobservedIndex U ν K (measurable_snd hs)]
  have he : MeasurableEquiv.prodAssoc.symm ⁻¹' (Prod.snd ⁻¹' S : Set ((I × A) × B)) =
      univ ×ˢ (Prod.snd ⁻¹' S) := by
    ext p
    exact ⟨fun h => ⟨mem_univ _,h⟩, fun h => h.2⟩
  rw [he,Measure.prod_prod,measure_univ,one_mul]

variable [Nonempty I] [DecidableEq I] (M : GeneralPOVM Y (Word m n)) (t : f < m)
    (k : r ≤ f) (hr : 0 < r) {ε : ℝ}
    (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ)) [IsMarkovKernel K]

theorem trialHit (he : 0 < ε) (hs : ε ≤ 1/1024) :
    (plantedLaw I M t r (256*ε) ⊗ₘ Kernel.prodMkLeft I K) (pickEvent ε _ I) =
      ∫⁻ j, (K.sectL (assignedList ε j) ∘ₘ plantedRecords M t k hr j.2.2.1) (picks ε j.1)
      ∂trialLaw I m f := by
  rw [← (trialExperiments I M t k hr he hs).1]
  exact viewPayoff (trialLaw I m f) (trialKernel M t k hr I) Prod.fst (assignedList ε)
    measurable_fst (assignedListMeas ε) K (pickPairMeas ε)

include hr in
theorem trialCross (he : 0 < ε) (hs : ε ≤ 1/1024) :
    (((recordPrior M r).prod (Measure.pi (fun _ : I => gueLaw m))) ⊗ₘ K)
      (Prod.snd ⁻¹' crosses ε I) =
    ∫⁻ j, (K.sectL j.2.1 ∘ₘ plantedRecords M t k hr j.2.2.1) (crosses ε I)
      ∂trialLaw I m f := by
  let := marginalProbability M t.le k hr
  rw [← ignoreIndex (uniformOn (univ : Set I)) _ _ (crossesMeas ε I)]
  change (independentLaw I M r ⊗ₘ Kernel.prodMkLeft I K) _ = _
  rw [← (trialExperiments I M t k hr he hs).2]
  exact viewPayoff (trialLaw I m f) (trialKernel M t k hr I) Prod.fst (fun p => p.2.1)
    measurable_fst measurable_snd.fst K (measurable_snd (crossesMeas ε I))

end
end TrimmedKeyl487
