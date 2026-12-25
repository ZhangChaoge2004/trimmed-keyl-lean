import Papers.TrimmedKeyl487.ColumnMean
import Papers.TrimmedKeyl487.RestrictPOVM

open QIT Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m f r : ℕ} (h : f ≤ m) (k : r ≤ f)

theorem nestedRead (U : Rotation m) (W : Rotation f) (A : CMatrix (Fin m)) :
    (nestedProjector h k U W * A).trace =
      (randomProjector k W * ((randomFrame h U)ᴴ * A * randomFrame h U)).trace := by
  unfold nestedProjector randomProjector
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (randomFrame h U)]
  simp only [Matrix.mul_assoc]

theorem nestedMean [NeZero f] (U : Rotation m) (A : CMatrix (Fin m)) :
    (∫ W, (nestedProjector h k U W * A).trace.re ∂rotations f) =
      r * ((randomProjector h U * A).trace.re / f) := by
  simp only [nestedRead]
  rw [projectorMean,randomProjector,trace_mul_cycle (randomFrame h U)ᴴ]

variable [NeZero m] (t : f < m)

def plantedState (p : CMatrix (Fin m) × Rotation f) :=
  (r:ℝ)⁻¹ • plantedPlane t k p.1 p.2

theorem plantedStateProperties (hr : 0 < r) (p : CMatrix (Fin m) × Rotation f) :
    (plantedState k t p).PosSemidef ∧ (plantedState k t p).trace = 1 ∧
    (plantedState k t p)^2 = (r:ℝ)⁻¹ • plantedState k t p := by
  let U := planeLift t.le (topPlane t p.1)
  refine ⟨planePositive (randomFrame t.le U * randomFrame k p.2),
    planeTrace (nestedIso (randomFrameIso t.le U) (randomFrameIso k p.2)) hr,?_⟩
  rw [sq,plantedState,Matrix.smul_mul,Matrix.mul_smul,(plantedIsPlane t k p.1 p.2).2.1]

theorem plantedStateRank (hr : 0 < r) (p : CMatrix (Fin m) × Rotation f) :
    (plantedState k t p).rank = r :=
  planeRank (nestedIso (randomFrameIso t.le (planeLift t.le (topPlane t p.1)))
    (randomFrameIso k p.2)) hr

theorem plantedStateMeasurable : Measurable (plantedState k t) :=
  by
    apply Measurable.of_eval_matrix
    intro i j
    exact (plantedPlaneMeasurable k t).eval_matrix.const_smul (r:ℝ)⁻¹

def stateRead (p : CMatrix (Fin m) × Rotation f) (A : CMatrix (Fin m)) :=
  (plantedState k t p * A).trace.re

theorem stateReadMean [NeZero f] (hr : 0 < r) (X A : CMatrix (Fin m)) :
    (∫ W, stateRead k t (X,W) A ∂rotations f) = (topPlane t X * A).trace.re / f := by
  simp only [stateRead,plantedState,plantedPlane,drawnPlane,Matrix.smul_mul,
    trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [integral_const_mul,nestedMean,planeLiftTop,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr hr.ne')]

theorem measurableStateRead {A : CMatrix (Fin m) × Rotation f → CMatrix (Fin m)}
    (ha : Measurable A) : Measurable (fun p => stateRead k t p (A p)) :=
  (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
    (measurableCProduct (plantedStateMeasurable k t) ha)

end
end TrimmedKeyl487
