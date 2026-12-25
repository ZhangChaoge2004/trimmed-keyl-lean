import Papers.TrimmedKeyl487.RSKRowsAction

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskImageTrace (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (a : Diagram d n) :
    rskImageWeight p a ≤ (repAction a (diagState p)).trace.re := by
  rw [← rskDiagonalTrace]
  exact rskTraceBound (physicalPositive a (diagPositive hp)) (rskRowsAction p a)

theorem rskPhysicalBound (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) ≤ (physicalWeight a (diagState p)).re := by
  refine (rskMassBound p hp a).trans ?_
  rw [physicalWeight,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (rskImageTrace p hp a) (by positivity)

end TrimmedKeyl487
