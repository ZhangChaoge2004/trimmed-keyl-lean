import Papers.TrimmedKeyl487.CenteredTraceExp

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem goodCenteredWeight (ρ A : CMatrix (Fin d)) (n : ℕ) (t x : ℝ) :
    {z : Outcome d n | (jCount z : ℝ) ≤ n*x/4}.indicator
      (fun z => Real.exp (n*t*TKBounds.queryError decoder ρ A z)) =
      fun z => Real.exp (-(n*t*(ρ*A).trace.re)) * goodRecordWeight A t x z := by
  funext z
  unfold goodRecordWeight
  by_cases hg : (jCount z : ℝ) ≤ n*x/4
  · rw [Set.indicator_of_mem (show z ∈ {z : Outcome d n | (jCount z : ℝ) ≤ n*x/4} from hg),
      Set.indicator_of_mem (show z ∈ {z : Outcome d n | (jCount z : ℝ) ≤ n*x/4} from hg),
      ← Real.exp_add,TKBounds.queryError]
    congr 1
    ring
  · simp [Set.indicator,hg]

end
end TrimmedKeyl487
