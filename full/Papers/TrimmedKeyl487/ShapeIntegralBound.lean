import Papers.TrimmedKeyl487.CutFullOrder

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem shapeIntegralBound (h : Fin k → Fin (d+1)) (K : ℕ)
    {q : ℕ} (hq : rowCount (shortCols h K) ≤ q) {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    (∫ U, flowWeight (shortCols h K) A t U * trimDensity h K σ U ∂TKBounds.flagHaar d) ≤
      Real.exp (t * discarded h K + ((∑ i, (h i).val : ℕ) + q * (A*A).trace.re) * t^2) *
        (exp (t • modelGen h A) * σ).trace.re := by
  refine (retainedMixedMoment h K hq hp ha hn ht hh).trans ?_
  have hb := mul_le_mul_of_nonneg_left (cutFullTrace h K hp ha hn ht hh)
    (Real.exp_pos (q * (A*A).trace.re * t^2)).le
  rw [← mul_assoc,← Real.exp_add] at hb
  refine hb.trans_eq ?_
  congr 2
  ring

end
end TrimmedKeyl487
