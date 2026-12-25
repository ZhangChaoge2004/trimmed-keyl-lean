import Papers.TrimmedKeyl487.ProjectionRank
import QIT.States.Geometry.PureTargetFidelity

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}

theorem pureTargetPlane (ψ : PureVector (Fin d)) : isPlane 1 ψ.state.matrix :=
  ⟨ψ.state.pos.isHermitian,ψ.state_matrix_mul_self,by rw [ψ.state.trace_eq_one]; simp⟩

theorem pureTargetBudget [NeZero d] (ψ : PureVector (Fin d)) :
    let P := ψ.state.matrix
    let B := P - (P.trace/(d:ℂ)) • (1 : CMatrix (Fin d))
    P.rank = 1 ∧ ‖P‖ ≤ 1 ∧ (Bᴴ*B).trace.re = 1-1/(d:ℝ) ∧ (Bᴴ*B).trace.re < 1 := by
  have hp := pureTargetPlane ψ
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(projectionPlane hp.1 hp.2.1).mp hp,projectionNorm hp,?_⟩
  rw [projectionCentered hp,Nat.cast_one,one_mul]
  exact ⟨rfl,sub_lt_self _ (by positivity)⟩

theorem pureTargetRead (ρ : State (Fin d)) (ψ : PureVector (Fin d)) :
    ρ.squaredFidelity ψ.state = (ρ.matrix * ψ.state.matrix).trace.re ∧
      (ρ.matrix * ψ.state.matrix).trace = star ψ.amp ⬝ᵥ (ρ.matrix *ᵥ ψ.amp) := by
  refine ⟨ρ.squaredFidelity_pure_right_eq_trace ψ,?_⟩
  change (ρ.matrix * vecMulVec ψ.amp (star ψ.amp)).trace = _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

end
end TrimmedKeyl487
