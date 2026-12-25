import Papers.TrimmedKeyl487.RSKDiagonalAction

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskDiagonalWeights (p : Fin d → ℝ) (a : Diagram d n) : CMatrix (RSKImage a) :=
  diagonal (fun t => (rskTableWeight p t.val : ℂ))

theorem rskRowsAction (p : Fin d → ℝ) (a : Diagram d n) :
    rskSelectRows a * repAction a (diagState p) = rskDiagonalWeights p a * rskSelectRows a := by
  have hx := modelBasisAction (heights a) (diagState p)
  rw [rskDiagonalAction] at hx
  ext t j
  have he := congrFun (congrFun hx (rskFlagIndex t)) j
  rw [diagonal_mul,rskFlagWeight] at he
  rw [rskDiagonalWeights,diagonal_mul]
  exact he.symm

theorem rskDiagonalTrace (p : Fin d → ℝ) (a : Diagram d n) :
    (rskDiagonalWeights p a).trace.re = rskImageWeight p a := by
  simp [rskDiagonalWeights,Matrix.trace,Complex.re_sum,rskImageWeight]

end TrimmedKeyl487
