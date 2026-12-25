import Papers.TrimmedKeyl487.RowProjector
import Papers.TrimmedKeyl487.FullEffect

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} [NeZero d]

theorem rowBorn (hn : 0 < n) {ρ : CMatrix (Fin d)} (hρ : ρ.IsHermitian) (U : Rotation d) :
    (fullEffect (rowLabel d n) U * tensorPowMatrix ρ n).trace.re =
      (sectorDim (rowLabel d n) d : ℝ) * (flagShare ρ U)^n := by
  have hk := (cutoffBounds (Nat.pos_of_ne_zero (NeZero.ne d)) hn).1
  rw [fullEffect,sectorLiftTrace,jointState,(rowMultiplicity d n).1,one_smul,rowTrimDensity n hk,
    Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  exact congrArg _ (rowSandwich n hρ (firstFlagPlane U))

theorem rankOneBorn (hn : 0 < n) {ρ : CMatrix (Fin d)} (hρ : ρ.IsHermitian)
    (hr : ρ.rank ≤ 1) (a : Diagram d n) (U : Rotation d) :
    (fullEffect a U * tensorPowMatrix ρ n).trace.re =
      if a = rowLabel d n then (sectorDim (rowLabel d n) d : ℝ) * (flagShare ρ U)^n else 0 := by
  split
  next ha => rw [ha,rowBorn hn hρ]
  next ha => rw [fullEffect,sectorLiftTrace,jointState,outsideRow hr ha,smul_zero,
    Matrix.zero_mul,trace_zero,Complex.zero_re]

end
end TrimmedKeyl487
