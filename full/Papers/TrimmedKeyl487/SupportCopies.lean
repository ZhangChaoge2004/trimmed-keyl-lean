import Papers.TrimmedKeyl487.SupportMarginal
import Papers.TrimmedKeyl487.LiftBook

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}
variable (e : Fin s ⊕ Fin t ≃ Fin n)
open QIT.TensorPower

def copiedIndex {I J : Type} (u : I ≃ J) (N : ℕ) :
    TensorPower I N ≃ TensorPower J N :=
  (tensorPowerEquiv N).trans ((Equiv.arrowCongr (Equiv.refl (Fin N)) u).trans
    (tensorPowerEquiv N).symm)

theorem supportStateCopies {I : Type} [Fintype I] [DecidableEq I] (ρ : State I) (N : ℕ) :
    (ρ.tensorPower N).matrix = tensorPowMatrix ρ.matrix N := by
  ext x y
  rw [QIT.State.tensorPower_matrix_apply,copiesEntry]

theorem copiedReindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (u : I ≃ J) (ρ : State I) (N : ℕ) :
    ((ρ.reindex u).tensorPower N).matrix =
      (tensorPowMatrix ρ.matrix N).submatrix (copiedIndex u N).symm (copiedIndex u N).symm := by
  ext x y
  simp [QIT.State.tensorPower_matrix_apply,State.reindex_matrix,copiesEntry,copiedIndex,
    Equiv.arrowCongr]

def groupedIndex (N : ℕ) : TensorPower (Fin (2^n)) N ≃
    TensorPower (Fin (2^s)) N × TensorPower (Fin (2^t)) N :=
  (copiedIndex (supportIndex e) N).trans (tensorPowerProdEquiv _ _ N)

theorem discardedSupportCopies (ρ : State (Fin (2^n))) (N : ℕ) :
    partialTraceB ((tensorPowMatrix ρ.matrix N).submatrix
      (groupedIndex e N).symm (groupedIndex e N).symm) =
      tensorPowMatrix (supportState e ρ).matrix N := by
  have h := congrArg State.matrix
    (State.tensorPowerBipartite_marginalA (ρ.reindex (supportIndex e)) N)
  rw [State.tensorPowerBipartite_marginalA_matrix,copiedReindex,submatrix_submatrix,
    supportStateCopies] at h
  exact h

def supportLift {N : ℕ} (E : CMatrix (TensorPower (Fin (2^s)) N)) :=
  (Matrix.kronecker E (1 : CMatrix (TensorPower (Fin (2^t)) N))).submatrix
    (groupedIndex e N) (groupedIndex e N)

theorem supportBorn {N : ℕ} (ρ : State (Fin (2^n))) (E : CMatrix (TensorPower (Fin (2^s)) N)) :
    (supportLift e E * tensorPowMatrix ρ.matrix N).trace =
      (E * tensorPowMatrix (supportState e ρ).matrix N).trace := by
  rw [trace_mul_comm,supportLift,relabelPair,trace_mul_kronecker_one_right_eq_partialTraceB,
    discardedSupportCopies,trace_mul_comm]

end
end TrimmedKeyl487
