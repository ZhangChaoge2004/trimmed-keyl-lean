import Papers.TrimmedKeyl487.RetainedTraceOrder

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem retainedExponential (h : Fin k → Fin (d+1)) {q : ℕ} (hq : rowCount h ≤ q)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    flowL h A t ≤ Real.exp (q * (A*A).trace.re * t^2) • exp (flowExponent h A t) :=
  (flowEndpoint h ha hn ht (by linarith)).trans
    (smul_le_smul_of_nonneg_right (Real.exp_le_exp.mpr (retainedShiftBound h hq ha ht hh))
      (retainedExpPositive h ha t).nonneg)

theorem retainedMixedMoment (h : Fin k → Fin (d+1)) (K : ℕ) {q : ℕ}
    (hq : rowCount (shortCols h K) ≤ q) {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    (∫ U, flowWeight (shortCols h K) A t U * trimDensity h K σ U ∂TKBounds.flagHaar d) ≤
      Real.exp (q * (A*A).trace.re * t^2) *
        (cutEffect h K (exp (flowExponent (shortCols h K) A t)) * σ).trace.re := by
  rw [trimIntegral h K σ _ (flowWeightContinuous _ _ _)]
  have he := retainedTraceOrder (retainedPositive h K hp) (retainedExponential _ hq ha hn ht hh)
  rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,
    retainedPairing h K σ (exp (flowExponent (shortCols h K) A t)),trace_mul_comm σ] at he
  exact he

end
end TrimmedKeyl487
