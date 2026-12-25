import Papers.TrimmedKeyl487.LiftedWeight
import Papers.TrimmedKeyl487.PlantedRead

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {m f r n : ℕ} {Y : Type} [MeasurableSpace Y]

def pointFunctional (a : Diagram m n) (h : f ≤ m) (r : ℕ) (U : Rotation m) :
    CMatrix (RepIndex a) →ₗ[ℝ] ℝ :=
  (((r : ℝ)⁻¹)^n * ((sectorDim a r : ℝ) / sectorDim a f)) •
    pairRe (repAction a (randomProjector h U))

variable [NeZero f] (M : GeneralPOVM Y (Word m n)) (h : f ≤ m) (k : r ≤ f)

theorem pointAveraged (a : Diagram m n) (E : CMatrix (RepIndex a)) (U : Rotation m) :
    averagedLikelihood a E h k U = pointFunctional a h r U E := by
  rw [innerLikelihood,planeScore,trace_mul_comm]
  rfl

include k in
theorem pointFactor (a : Diagram m n) (y : Y) (U : Rotation m) :
    marginalAt M a r y * posteriorDensity M h r (a,y) U =
      pointFunctional a h r U (schurDensity M a y) :=
  (posteriorFactor a _ (densityPositive M a y) h k U).trans (pointAveraged h k a _ U)

include k in
theorem pointRestriction (U : Rotation m) (S : Set (Record m n Y))
    (a : Diagram m n) (y : Y) :
    marginalAt M a r y * S.indicator (fun z => posteriorDensity M h r z U) (a,y) =
    (labelSlice a S).indicator (fun y => pointFunctional a h r U (schurDensity M a y)) y := by
  by_cases hy : (a,y) ∈ S
  · rw [indicator_of_mem hy,indicator_of_mem (show y ∈ labelSlice a S from hy)]
    exact pointFactor M h k a y U
  · rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ labelSlice a S from hy),mul_zero]

include k in
theorem pointIntegrable (U : Rotation m) {S : Set (Record m n Y)} (hs : MeasurableSet S)
    (a : Diagram m n) :
    Integrable (fun y => marginalAt M a r y *
      S.indicator (fun z => posteriorDensity M h r z U) (a,y)) (traceMeasure M) := by
  simp_rw [pointRestriction M h k U S a]
  exact ((pointFunctional a h r U).toContinuousLinearMap.integrable_comp
    (densityIntegral M a).1).indicator (sliceMeasurable a hs)

theorem pointBorn (U : Rotation m) {S : Set (Record m n Y)} (hs : MeasurableSet S) :
    (∫ W, experimentBorn M S h k U W ∂rotations f) =
      ∫ z in S, posteriorDensity M h r z U ∂recordPrior M r := by
  rw [averagedSlices h k M hs,← integral_indicator hs,
    (recordPriorIntegral M r _ (pointIntegrable M h k U hs)).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [pointRestriction M h k U S a]
  rw [integral_indicator (sliceMeasurable a hs),pointAveraged,sliceEffect,
    ← (densityIntegral M a).2 _ (sliceMeasurable a hs)]
  symm
  exact (pointFunctional a h r U).toContinuousLinearMap.integral_comp_comm
    (show IntegrableOn (schurDensity M a) (labelSlice a S) (traceMeasure M) from
      (densityIntegral M a).1.integrableOn)

variable [NeZero m] (t : f < m)

theorem liftedBorn (X : CMatrix (Fin m)) {S : Set (Record m n Y)} (hs : MeasurableSet S) :
    (∫ W, ((schurRefinement M).effect S * tensorPowMatrix (plantedState k t (X,W)) n).trace.re
        ∂rotations f) =
      ∫ z in S, liftedWeight M t r z X ∂recordPrior M r := by
  let U := planeLift t.le (topPlane t X)
  have he (z : Record m n Y) : liftedWeight M t r z X = posteriorDensity M t.le r z U := by
    unfold liftedWeight
    rw [← projectedFrame M t.le r z U]
    unfold U
    rw [planeLiftTop]
  simp_rw [he]
  exact pointBorn M t.le k U hs

end
end TrimmedKeyl487
