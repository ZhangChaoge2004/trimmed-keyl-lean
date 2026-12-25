import Papers.TrimmedKeyl487.MatrixKet
import Papers.TrimmedKeyl487.WordMatrix
import QIT.Symmetry.DeFinetti.RennerProjectors

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d s : ℕ}

theorem groupedAmplitude (n : ℕ) (W : Matrix (Fin d) (Fin s) ℂ) (ht : (W*Wᴴ).trace = 1) :
    (((matrixKet W ht).tensorPower n).reindex (tensorPowerProdEquiv _ _ n)).amp =
      matrixVec (wordMatrix n W) := by
  funext z
  rw [PureVector.reindex_amp,PureVector.tensorPower_amp_eq_fin_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tensorPowerProdEquiv_apply,Equiv.apply_symm_apply]
  rfl

theorem groupedMarginal (n : ℕ) (W : Matrix (Fin d) (Fin s) ℂ) (ht : (W*Wᴴ).trace = 1) :
    partialTraceB ((((matrixKet W ht).tensorPower n).reindex
      (tensorPowerProdEquiv _ _ n)).state.matrix) = tensorPowMatrix (W * Wᴴ) n := by
  rw [PureVector.state_matrix,groupedAmplitude,matrixMarginal,wordMatrixProjector]

end
end TrimmedKeyl487
