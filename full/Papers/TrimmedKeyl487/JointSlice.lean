import Papers.TrimmedKeyl487.PlanePosterior

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {Y : Type} [MeasurableSpace Y] {d n b r : ℕ} (a : Diagram d n)
  (E : CMatrix (RepIndex a)) (h : b ≤ d) (k : r ≤ b)

theorem frameLikelihoodContinuous (U : Rotation d) :
    Continuous (frameLikelihood a E h k U) := by
  have hw : Continuous (fun W => randomFrame h U * randomFrame k W) :=
    continuous_const.matrix_mul (randomFrameContinuous k)
  have hx : Continuous (fun W => nestedProjector h k U W) :=
    hw.matrix_mul hw.matrix_conjTranspose
  unfold frameLikelihood
  exact continuous_const.mul ((scoreContinuous a E).comp hx)

theorem averagedContinuous [NeZero b] :
    Continuous (averagedLikelihood a E h k) := by
  have he := funext (innerLikelihood a E h k)
  rw [he]
  exact continuous_const.mul ((scoreContinuous a E).comp (outerContinuous h))

def sliceEffect (M : GeneralPOVM Y (Word d n)) (S : Set (Record d n Y)) (a : Diagram d n) :=
  blockEffect (jointBlocks d n) a (M.effect (labelSlice a S))

def experimentBorn (M : GeneralPOVM Y (Word d n)) (S : Set (Record d n Y))
    (h : b ≤ d) (k : r ≤ b) (U : Rotation d) (W : Rotation b) :=
  ((schurRefinement M).effect S *
    tensorPowMatrix (planeState (randomFrame h U * randomFrame k W)) n).trace.re

theorem experimentSlices (M : GeneralPOVM Y (Word d n)) {S : Set (Record d n Y)}
    (hs : MeasurableSet S) (U : Rotation d) (W : Rotation b) :
    experimentBorn M S h k U W = ∑ a, frameLikelihood a (sliceEffect M S a) h k U W := by
  rw [experimentBorn,refinedEvent M (planePositive _).isHermitian hs,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [planeRep,Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_natCast r,
    ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

variable [NeZero d] [NeZero b]

omit [NeZero d] in
theorem averagedSlices (M : GeneralPOVM Y (Word d n)) {S : Set (Record d n Y)}
    (hs : MeasurableSet S) (U : Rotation d) :
    (∫ W, experimentBorn M S h k U W ∂rotations b) =
      ∑ a, averagedLikelihood a (sliceEffect M S a) h k U := by
  simp_rw [experimentSlices h k M hs U]
  exact integral_finsetSum _ fun a _ =>
    (frameLikelihoodContinuous a (sliceEffect M S a) h k U).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def sliceFunctional (a : Diagram d n) (h : b ≤ d) (r : ℕ) (A : Set (Rotation d)) :
    CMatrix (RepIndex a) →ₗ[ℝ] ℝ :=
  (((r : ℝ)⁻¹)^n * ((sectorDim a r : ℝ) / sectorDim a b)) •
    pairRe (∫ U in A, repAction a (randomProjector h U) ∂rotations d)

theorem sliceIntegral (A : Set (Rotation d)) :
    (∫ U in A, averagedLikelihood a E h k U ∂rotations d) = sliceFunctional a h r A E := by
  have hi : Integrable (fun U => repAction a (randomProjector h U)) (rotations d) :=
    ((repContinuous a).comp (outerContinuous h)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [innerLikelihood a E h k]
  unfold planeScore
  rw [integral_const_mul,integralPairRe hi.integrableOn,trace_mul_comm E]
  rfl

include k in
theorem slicePosterior (he : E.PosSemidef) (A : Set (Rotation d)) :
    marginalDensity a E r * (∫ U in A, framePosterior a E h r U ∂rotations d) =
      sliceFunctional a h r A E := by
  rw [← integral_const_mul,← sliceIntegral a E h k]
  simp_rw [posteriorFactor a E he h k]

theorem integratedPosterior (M : GeneralPOVM Y (Word d n)) (A : Set (Rotation d))
    {B : Set Y} (hb : MeasurableSet B) :
    (∫ y in B, marginalDensity a (schurDensity M a y) r *
      (∫ U in A, framePosterior a (schurDensity M a y) h r U ∂rotations d) ∂traceMeasure M) =
    ∫ U in A, averagedLikelihood a (blockEffect (jointBlocks d n) a (M.effect B))
      h k U ∂rotations d := by
  simp_rw [fun y => slicePosterior a _ h k (densityPositive M a y) A]
  rw [sliceIntegral,← (densityIntegral M a).2 B hb]
  exact (sliceFunctional a h r A).toContinuousLinearMap.integral_comp_comm
    (show IntegrableOn (schurDensity M a) B (traceMeasure M) from
      (densityIntegral M a).1.integrableOn)

theorem jointPosterior (M : GeneralPOVM Y (Word d n)) (A : Set (Rotation d))
    {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    (∫ U in A, ∫ W, experimentBorn M S h k U W ∂rotations b ∂rotations d) =
      ∑ a : Diagram d n, ∫ y in labelSlice a S,
        marginalDensity a (schurDensity M a y) r *
        (∫ U in A, framePosterior a (schurDensity M a y) h r U ∂rotations d) ∂traceMeasure M := by
  simp_rw [averagedSlices h k M hs]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact (integratedPosterior a h k M A (sliceMeasurable a hs)).symm
  · intro a _
    exact ((averagedContinuous a (sliceEffect M S a) h k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn

end
end TrimmedKeyl487
