import Papers.TrimmedKeyl487.GroupedMarginal
import QIT.Coding.Classical.HSW

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d s H n : ℕ}

theorem relabelPair {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (X : CMatrix I) (B : CMatrix J) :
    (X * B.submatrix e e).trace = (X.submatrix e.symm e.symm * B).trace := by
  rw [← permutedTrace e.symm (X * _),← submatrix_mul_equiv _ _ _ e.symm,
    submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id]

def liftBook (s : ℕ) (E : POVM (Fin H) (Word d n)) :
    POVM (Fin H) (TensorPower (Fin d × Fin s) n) :=
  (E.hswTensorRightIdentity (Word s n)).hswReindex (tensorPowerProdEquiv _ _ n).symm

theorem liftBookTrace (E : POVM (Fin H) (Word d n)) (W : Matrix (Fin d) (Fin s) ℂ)
    (ht : (W * Wᴴ).trace = 1) (i : Fin H) :
    (((matrixKet W ht).tensorPower n).state.matrix * (liftBook s E).effects i).trace =
      (tensorPowMatrix (W*Wᴴ) n * E.effects i).trace := by
  let e := tensorPowerProdEquiv (Fin d) (Fin s) n
  let B := Matrix.kronecker (E.effects i) (1 : CMatrix (Word s n))
  change (((matrixKet W ht).tensorPower n).state.matrix * B.submatrix e e).trace = _
  rw [relabelPair]
  have h := groupedMarginal n W ht
  rw [PureVector.reindex_state,State.reindex_matrix] at h
  unfold B e
  rw [← h]
  exact trace_mul_kronecker_one_right_eq_partialTraceB _ (E.effects i)

end
end TrimmedKeyl487
