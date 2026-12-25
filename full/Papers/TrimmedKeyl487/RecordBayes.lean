import Papers.TrimmedKeyl487.RecordPrior

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {Y : Type} [MeasurableSpace Y] {d n b r : ℕ}
  (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (k : r ≤ b)

theorem priorSupport (r : ℕ) :
    ∀ᵐ z ∂recordPrior M r, 0 < marginalAt M z.1 r z.2 := by
  unfold recordPrior
  rw [ae_finsetSum_measure_iff]
  intro a _
  rw [(measurableEmbedding_prodMk_left a).ae_map_iff,labelPrior,
    ae_withDensity_iff (marginalAtMeasurable M a r).ennreal_ofReal]
  exact Filter.Eventually.of_forall fun y hy => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hy)

include k in
theorem posteriorFormulaAE (hr : 0 < r) :
    ∀ᵐ z ∂recordPrior M r,
      0 < sectorDim z.1 b ∧ 0 < (schurDensity M z.1 z.2).trace.re ∧ ∀ U,
        posteriorDensity M h r z U = ((sectorDim z.1 d : ℝ) / sectorDim z.1 b) *
          (planeScore z.1 (schurDensity M z.1 z.2) (randomProjector h U) /
            (schurDensity M z.1 z.2).trace.re) := by
  filter_upwards [priorSupport M r] with z hz
  exact posteriorPositiveFormula z.1 _ h k hr hz

theorem posteriorDensityNonneg (r : ℕ) (z : Record d n Y) (U : Rotation d) :
    0 ≤ posteriorDensity M h r z U :=
  framePosteriorNonneg _ _ (densityPositive M z.1 z.2) h r U

theorem posteriorDensityContinuous (r : ℕ) (z : Record d n Y) :
    Continuous (posteriorDensity M h r z) :=
  framePosteriorContinuous z.1 _ h r

variable [NeZero d] [NeZero b]

include k in
theorem restrictedPosterior (A : Set (Rotation d))
    {S : Set (Record d n Y)} (hs : MeasurableSet S) (a : Diagram d n) :
    Integrable (fun y => marginalAt M a r y *
      S.indicator (posteriorMass M h r A) (a,y)) (traceMeasure M) := by
  have he : (fun y => marginalAt M a r y * S.indicator (posteriorMass M h r A) (a,y)) =
      (labelSlice a S).indicator (fun y => sliceFunctional a h r A (schurDensity M a y)) := by
    funext y
    by_cases hy : (a,y) ∈ S
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (show y ∈ labelSlice a S from hy)]
      exact slicePosterior a _ h k (densityPositive M a y) A
    · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem (show y ∉ labelSlice a S from hy)]
      exact mul_zero _
  rw [he]
  exact ((sliceFunctional a h r A).toContinuousLinearMap.integrable_comp
    (densityIntegral M a).1).indicator (sliceMeasurable a hs)

theorem posteriorEvent (A : Set (Rotation d)) {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    (∫ U in A, ∫ W, experimentBorn M S h k U W ∂rotations b ∂rotations d) =
    ∫ z in S, posteriorMass M h r A z ∂recordPrior M r := by
  rw [jointPosterior h k M A hs,← integral_indicator hs,
    (recordPriorIntegral M r _ (restrictedPosterior M h k A hs)).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_indicator (sliceMeasurable a hs)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (a,y) ∈ S
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (show y ∈ labelSlice a S from hy)]
    rfl
  · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem (show y ∉ labelSlice a S from hy),
      mul_zero]

theorem recordMarginal (hr : 0 < r) {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    (∫ U, ∫ W, experimentBorn M S h k U W ∂rotations b ∂rotations d) =
      (recordPrior M r).real S := by
  let := marginalProbability M h k hr
  have he (z : Record d n Y) : posteriorMass M h r Set.univ z = 1 := by
    rw [posteriorMass,setIntegral_univ]
    exact posteriorIntegral z.1 _ h k
  have ht := posteriorEvent M h k Set.univ hs
  simpa only [setIntegral_univ,he,setIntegral_const,smul_eq_mul,mul_one] using ht

end
end TrimmedKeyl487
