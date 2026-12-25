import Papers.TrimmedKeyl487.RSKDiagonalLaw

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskTraceIdentity (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (a : Diagram d n) : rskImageWeight p a = (repAction a (diagState p)).trace.re := by
  refine le_antisymm (rskImageTrace p hp a) ?_
  have he := rskMassBound p hp a
  rw [rskDiagonalLaw p hp hn,rskPhysicalFactor] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr (multiplicityPos a))

theorem rskShapeFormula (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) =
      (Fintype.card (StandardTableau a) : ℝ) * rskImageWeight p a := by
  rw [rskDiagonalLaw p hp hn,rskPhysicalFactor,rskRecordingCount,rskTraceIdentity p hp hn]

end TrimmedKeyl487
