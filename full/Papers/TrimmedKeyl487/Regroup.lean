import Papers.TrimmedKeyl487.FactorMatrix
import Papers.TrimmedKeyl487.PlantedRecords

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

def copiesByRun (d n b : ℕ) : Word d (b*n) ≃ (Fin b → Word d n) :=
  (tensorPowerEquiv _).trans
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin d))).trans
      ((Equiv.curry _ _ _).trans
        (Equiv.arrowCongr (Equiv.refl _) (tensorPowerEquiv n).symm)))

variable {d n b : ℕ}

theorem copiesByRunEntry (x : Word d (b*n)) (i : Fin b) (j : Fin n) :
    tensorPowerEquiv n (copiesByRun d n b x i) j = tensorPowerEquiv _ x (finProdFinEquiv (i,j)) := by
  change tensorPowerEquiv n ((tensorPowerEquiv n).symm
    (fun j => tensorPowerEquiv (b*n) x (finProdFinEquiv (i,j)))) j = _
  rw [Equiv.apply_symm_apply]

theorem regroupCopies (ρ : CMatrix (Fin d)) (n b : ℕ) :
    tensorPowMatrix ρ (b*n) = (factorMatrix (fun _ : Fin b => tensorPowMatrix ρ n)).submatrix
      (copiesByRun d n b) (copiesByRun d n b) := by
  ext x y
  simp only [copiesEntry,submatrix_apply,factorEntry,copiesByRunEntry]
  rw [← (finProdFinEquiv (m := b) (n := n)).prod_comp,Fintype.prod_prod_type]

theorem groupedTrace (A : Fin b → CMatrix (Word d n)) (ρ : CMatrix (Fin d)) :
    ((factorMatrix A).submatrix (copiesByRun d n b) (copiesByRun d n b) *
      tensorPowMatrix ρ (b*n)).trace = ∏ i, (A i * tensorPowMatrix ρ n).trace := by
  rw [regroupCopies,submatrix_mul_equiv,← factorPair A (fun _ => tensorPowMatrix ρ n)]
  exact (copiesByRun d n b).sum_comp (fun x => (factorMatrix A *
    factorMatrix (fun _ : Fin b => tensorPowMatrix ρ n)) x x)

end
end TrimmedKeyl487
