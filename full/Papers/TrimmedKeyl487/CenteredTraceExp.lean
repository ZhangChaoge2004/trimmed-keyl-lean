import Papers.TrimmedKeyl487.GoodRecordIntegral

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem centeredMeanScalar (ρ A : CMatrix (Fin d)) : ((ρ*A).trace.re : ℂ) • (1 : CMatrix (Fin d)) =
      (ρ*A).trace.re • (1 : CMatrix (Fin d)) := by
    ext i j
    simp [Complex.real_smul]

theorem centeredTraceExp (ρ A : CMatrix (Fin d)) (t : ℝ) :
    (ρ * exp (t • (A - (ρ*A).trace.re • (1 : CMatrix (Fin d))))).trace.re =
      Real.exp (-(t * (ρ*A).trace.re)) * (ρ * exp (t • A)).trace.re := by
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,TKBounds.cartanShiftExponential,
    Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem centeredTraceHoeffding [NeZero d] {ρ A : CMatrix (Fin d)}
    (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (t : ℝ) :
    (ρ * exp (t • (A - (ρ*A).trace • (1 : CMatrix (Fin d))))).trace.re ≤
      Real.exp (t^2 / 2) := by
  rw [← traceRealPair hp.isHermitian ha]
  rw [centeredMeanScalar,centeredTraceExp]
  refine (mul_le_mul_of_nonneg_left (TKBounds.oneBodyTraceHoeffding ρ A hp hρ ha hb t)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_add_cancel_left]

theorem centeredPowerBound [NeZero d] {ρ A : CMatrix (Fin d)}
    (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (t : ℝ) (n : ℕ) :
    Real.exp (-(n*t*(ρ*A).trace.re)) * (ρ * exp (t • A)).trace.re ^ n ≤
      Real.exp (n*(t^2/2)) := by
  have h := centeredTraceHoeffding hp hρ ha hb t
  rw [← traceRealPair hp.isHermitian ha] at h
  rw [centeredMeanScalar,centeredTraceExp] at h
  have hn := mul_nonneg (Real.exp_pos (-(t * (ρ*A).trace.re))).le
    (TKBounds.cartanPositiveTrace _ _ hp (TKBounds.cartanExpPositive _ ha t))
  have hi := pow_le_pow_left₀ hn h n
  rwa [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,mul_neg,← mul_assoc] at hi

end
end TrimmedKeyl487
