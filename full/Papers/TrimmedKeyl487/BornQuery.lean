import Papers.TrimmedKeyl487.BornTest

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
  (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f)

theorem queryBornRect (hr : 0 < r) {S : Set (Record m n Y)} (hs : MeasurableSet S)
    {T : Set (CMatrix (Fin m))} (ht : MeasurableSet T) {α : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1) :
    let β := Real.sqrt (1-α^2)
    (∫⁻ X, plantedRecordProb M t k S X *
      gueLaw m {Z | α • X + β • Z ∈ T} ∂gueLaw m) =
    ∫⁻ z in S, tiltedQuery M t r α z T ∂recordPrior M r := by
  let β := Real.sqrt (1-α^2)
  let A := mixInput (E := CMatrix (Fin m)) α β ⁻¹' T
  have hf := realMixMeasurable m α β
  have hA : MeasurableSet A := hf ht
  have hg : Measurable (fun X => gueLaw m (Prod.mk X ⁻¹' A)) :=
    measurable_measure_prodMk_left hA
  refine (liftedBornTest M t k hr hs hg).trans ?_
  refine lintegral_congr fun z => ?_
  rw [← tiltedQueryLaw M t r z ha hu,Measure.map_apply hf ht,Measure.prod_apply hA]

theorem queryBornMarginal (hr : 0 < r) {S : Set (Record m n Y)} (hs : MeasurableSet S) :
    (∫⁻ X, plantedRecordProb M t k S X ∂gueLaw m) = recordPrior M r S := by
  have hh := inputBornRect M t k hr hs MeasurableSet.univ
  have h1 (z : Record m n Y) : tiltedInput M t r z univ = 1 := (tiltedInputProb M t k z).measure_univ
  simpa only [setLIntegral_univ,h1,setLIntegral_const,one_mul] using hh

theorem fullBornQuery (hr : 0 < r) {S : Set (Record m n Y)} (hs : MeasurableSet S)
    {T : Set (CMatrix (Fin m))} (ht : MeasurableSet T) {ε : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1/1024) :
    (∫⁻ X, ENNReal.ofReal (∫ W, ((schurRefinement M).effect S *
      tensorPowMatrix (plantedState k t (X,W)) n).trace.re ∂rotations f) *
      gueLaw m {Z | (256*ε) • X + Real.sqrt (1-(256*ε)^2) • Z ∈ T} ∂gueLaw m) =
    ∫⁻ z in S, ∫⁻ Y in T, ENNReal.ofReal (ouPosterior M t r (256*ε) z Y)
      ∂gueLaw m ∂recordPrior M r := by
  obtain ⟨ha,hb,_⟩ := plantedScale he hu
  refine (queryBornRect M t k hr hs ht ha.le (hb.trans (by norm_num))).trans ?_
  exact lintegral_congr fun z => withDensity_apply _ ht

end
end TrimmedKeyl487
