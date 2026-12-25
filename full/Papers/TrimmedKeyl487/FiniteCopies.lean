import Papers.TrimmedKeyl487.FactorRead
import Papers.TrimmedKeyl487.SupportCopies
import Papers.TrimmedKeyl487.FiniteBornLaw

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal
namespace TrimmedKeyl487
noncomputable section
variable {n N M : ℕ} {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
variable (E : POVM Y I)

def finiteCopies (N : ℕ) : POVM (Fin N → Y) (TensorPower I N) where
  effects z := ((productLocal (fun _ : Fin N => E)).effects z).submatrix
    (tensorPowerEquiv N) (tensorPowerEquiv N)
  pos z := ((productLocal (fun _ : Fin N => E)).pos z).submatrix _
  sum_eq_one := by
    ext i j
    have h := congrArg (fun A : CMatrix (Fin N → I) =>
      A (tensorPowerEquiv N i) (tensorPowerEquiv N j))
      (productLocal (fun _ : Fin N => E)).sum_eq_one
    simpa only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq] using h

omit [DecidableEq Y] in
theorem finiteCopiesPair (ρ : State I) (z : Fin N → Y) :
    ((ρ.tensorPower N).matrix * (finiteCopies E N).effects z).trace =
      ∏ i, (ρ.matrix * E.effects (z i)).trace := by
  have h : (ρ.tensorPower N).matrix =
      (factorMatrix (fun _ : Fin N => ρ.matrix)).submatrix
        (tensorPowerEquiv N) (tensorPowerEquiv N) := by
    ext x y
    exact QIT.State.tensorPower_matrix_apply _ _ _ _
  rw [h]
  change (_ * (factorMatrix (fun i => E.effects (z i))).submatrix
    (tensorPowerEquiv N) (tensorPowerEquiv N)).trace = _
  rw [submatrix_mul_equiv,traceIndex,factorPair]

end
end TrimmedKeyl487
