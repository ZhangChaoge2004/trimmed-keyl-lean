import Papers.TrimmedKeyl487.LabelLaw

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y] {μ : Measure Y}

def pairRe (E : CMatrix ι) : CMatrix ι →ₗ[ℝ] ℝ where
  toFun X := (E * X).trace.re
  map_add' X Y := by rw [Matrix.mul_add,trace_add,Complex.add_re]
  map_smul' c X := by rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul];rfl

theorem integralPairRe {f : Y → CMatrix ι} (hf : Integrable f μ) (E : CMatrix ι) :
    (∫ y, (E * f y).trace.re ∂μ) = (E * ∫ y, f y ∂μ).trace.re :=
  (pairRe E).toContinuousLinearMap.integral_comp_comm hf

omit [DecidableEq ι] in
theorem pairReScale (E X : CMatrix ι) (r b : ℕ) :
    (E * (((r : ℂ) / (b : ℂ)) • X)).trace.re =
      ((r : ℝ) / (b : ℝ)) * (E * X).trace.re := by
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_natCast r,
    ← Complex.ofReal_natCast b,← Complex.ofReal_div,Complex.re_ofReal_mul]

omit [DecidableEq ι] in
theorem zeroTraceRe {E : CMatrix ι} (he : E.PosSemidef) (hz : E.trace.re ≤ 0) : E = 0 := by
  have hp := Complex.nonneg_iff.mp he.trace_nonneg
  exact he.trace_eq_zero_iff.mp (Complex.ext (le_antisymm hz hp.1) hp.2.symm)

variable {d n b r : ℕ} (a : Diagram d n) (E : CMatrix (RepIndex a))

def planeScore (P : CMatrix (Fin d)) := (E * repAction a P).trace.re

def marginalDensity (r : ℕ) :=
  ((r : ℝ)⁻¹)^n * ((sectorDim a r : ℝ) / sectorDim a d) * E.trace.re

def frameLikelihood (h : b ≤ d) (k : r ≤ b) (U : Rotation d) (W : Rotation b) :=
  ((r : ℝ)⁻¹)^n * planeScore a E (nestedProjector h k U W)

def averagedLikelihood [NeZero b] (h : b ≤ d) (k : r ≤ b) (U : Rotation d) :=
  ∫ W, frameLikelihood a E h k U W ∂rotations b

theorem sectorDimensionPos : 0 < sectorDim a d :=
  (sectorDimPositive a d).mpr ((gridFitsIff a d).mp (gridFits a))

theorem scoreContinuous : Continuous (planeScore a E) :=
  (pairRe E).continuous_of_finiteDimensional.comp (repContinuous a)

theorem scoreNonneg (he : E.PosSemidef) {P : CMatrix (Fin d)} (hp : P.PosSemidef) :
    0 ≤ planeScore a E P :=
  (Complex.nonneg_iff.mp (positivePair he (physicalPositive a hp))).1

theorem frameLikelihoodNonneg (he : E.PosSemidef) (h : b ≤ d) (k : r ≤ b)
    (U : Rotation d) (W : Rotation b) : 0 ≤ frameLikelihood a E h k U W :=
  mul_nonneg (by positivity) (scoreNonneg a E he (posSemidef_self_mul_conjTranspose _))

theorem marginalNonneg (he : E.PosSemidef) (r : ℕ) : 0 ≤ marginalDensity a E r :=
  mul_nonneg (by positivity) (Complex.nonneg_iff.mp he.trace_nonneg).1

theorem innerLikelihood [NeZero b] (h : b ≤ d) (k : r ≤ b) (U : Rotation d) :
    averagedLikelihood a E h k U =
      ((r : ℝ)⁻¹)^n * ((sectorDim a r : ℝ) / sectorDim a b) *
        planeScore a E (randomProjector h U) := by
  have hi : Integrable (fun W => repAction a (nestedProjector h k U W)) (rotations b) :=
    ((repContinuous a).comp ((nestedContinuous h k).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold averagedLikelihood frameLikelihood planeScore
  rw [integral_const_mul,integralPairRe hi,innerPlane,pairReScale,mul_assoc]

theorem outerScore [NeZero d] (h : b ≤ d) :
    (∫ U, planeScore a E (randomProjector h U) ∂rotations d) =
      ((sectorDim a b : ℝ) / sectorDim a d) * E.trace.re := by
  have hi : Integrable (fun U => repAction a (randomProjector h U)) (rotations d) :=
    ((repContinuous a).comp (outerContinuous h)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show planeScore a E = fun P => (E * repAction a P).trace.re from rfl]
  rw [integralPairRe hi,outerPlane,pairReScale,Matrix.mul_one]

theorem averagedMarginal [NeZero d] [NeZero b] (h : b ≤ d) (k : r ≤ b) :
    (∫ U, averagedLikelihood a E h k U ∂rotations d) = marginalDensity a E r := by
  simp_rw [innerLikelihood]
  rw [integral_const_mul,outerScore,marginalDensity,← mul_assoc, mul_assoc _ (_ / _) (_ / _)]
  by_cases hb : 0 < sectorDim a b
  · rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hb.ne')]
  · have hr : sectorDim a r = 0 := Nat.eq_zero_of_not_pos fun hr =>
      hb ((sectorDimPositive a b).mpr (((sectorDimPositive a r).mp hr).trans k))
    simp [hr]

end
end TrimmedKeyl487
