import Papers.TrimmedKeyl487.KeylDrift

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def flowShift (A : CMatrix (Fin d)) := (rowCount h : ℝ) * (A*A).trace.re

def weightedEnvelope (A : CMatrix (Fin d)) (t : ℝ) : C(FlagUnitary d,ℝ) :=
  ⟨fun U => gradientEnvelope h A U * flowWeight h A t U,
    ((TKBounds.sectorReadContinuous h (A*A)).add continuous_const).mul
      (flowWeightContinuous h A t)⟩

theorem weightedSelfLe {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    weightedTurn h A A t ≤ (2:ℝ) • weightedEnvelope h A t := by
  intro U
  change TKBounds.sectorDirectional h A A U * flowWeight h A t U ≤
    2 * (gradientEnvelope h A U * flowWeight h A t U)
  have hh := (readSelf h ha U).2
  rw [(readCurve h A ha U).deriv] at hh
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem weightedCrossLe {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) (t : ℝ) :
    weightedTurn h A (A*A) t ≤ (2:ℝ) • weightedEnvelope h A t := by
  intro U
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  have hh := (le_abs_self _).trans (readCross h ha hn U)
  rw [(readCurve h A hb U).deriv] at hh
  change TKBounds.sectorDirectional h A (A*A) U * flowWeight h A t U ≤
    2 * (gradientEnvelope h A U * flowWeight h A t U)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

end
end TrimmedKeyl487
