import Papers.TrimmedKeyl487.FullSquareExponential

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] (h : Fin k → Fin (d+1)) (K : ℕ)

theorem cutFullOrder {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    cutEffect h K (exp (flowExponent (shortCols h K) A t)) ≤
      Real.exp (t * discarded h K + (∑ i, (h i).val : ℕ) * t^2) • exp (t • modelGen h A) := by
  rw [Real.exp_add,← smul_smul]
  exact (cutExponentialOrder h K ha hn ht hh).trans
    (smul_le_smul_of_nonneg_left (fullSquareOrder h ha hn ht hh) (Real.exp_pos _).le)

theorem cutFullTrace {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    (cutEffect h K (exp (flowExponent (shortCols h K) A t)) * σ).trace.re ≤
      Real.exp (t * discarded h K + (∑ i, (h i).val : ℕ) * t^2) *
        (exp (t • modelGen h A) * σ).trace.re := by
  have hb := retainedTraceOrder hp (cutFullOrder h K ha hn ht hh)
  rwa [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,trace_mul_comm σ,trace_mul_comm σ] at hb

end
end TrimmedKeyl487
