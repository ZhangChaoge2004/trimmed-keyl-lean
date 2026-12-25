import Papers.TrimmedKeyl487.GoodShapeIntegral

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem goodShapeSum {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {r : ℕ} (hr : ρ.rank ≤ r) {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) (n : ℕ) (x : ℝ) :
    (∑ a ∈ goodShapes d n x, goodShapeIntegral ρ a A t) ≤
      goodFactor d n r A t x * (ρ * exp (t • A)).trace.re ^ n := by
  refine (Finset.sum_le_sum (s := goodShapes d n x) (fun a hg =>
    goodShapeIntegralLe hp hr hg ha hn ht hh)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (repTraceRestore n hp ha t _) (Real.exp_pos _).le

end
end TrimmedKeyl487
