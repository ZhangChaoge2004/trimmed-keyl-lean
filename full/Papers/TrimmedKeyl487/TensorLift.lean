import Papers.TrimmedKeyl487.PureCopies
import QIT.States.Purification.ReferenceIsometry
import QIT.Core.POVMProbability

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensorLiftMatrix (V : ReferenceIsometry I J) (R : CMatrix I) (n : ℕ) :
    (V.tensorPower n).matrix * tensorPowMatrix R n * (V.tensorPower n).matrixᴴ =
      tensorPowMatrix (V.matrix * R * V.matrixᴴ) n := by
  induction n with
  | zero =>
    rw [tensorPowMatrix_zero,tensorPowMatrix_zero,Matrix.mul_one]
    ext i j
    cases i
    cases j
    change (∑ _ : TensorPower I 0, (1:ℂ)*star 1) = (1:ℂ)
    simp [QIT.tensorPower_card]
  | succ n ih =>
    let B := (V.tensorPower n).matrix
    change (V.matrix ⊗ₖ B) * (R ⊗ₖ tensorPowMatrix R n) * (V.matrix ⊗ₖ B)ᴴ =
      (V.matrix * R * V.matrixᴴ) ⊗ₖ tensorPowMatrix (V.matrix * R * V.matrixᴴ) n
    rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
    exact congrArg (fun M => (V.matrix * R * V.matrixᴴ) ⊗ₖ M) ih

theorem tensorLiftPure (V : ReferenceIsometry I J) (ψ : PureVector I) (φ : PureVector J)
    (h : V.matrix *ᵥ ψ.amp = φ.amp) (n : ℕ) :
    POVM.isometryLiftState (ψ.tensorPower n).state (V.tensorPower n).matrix
      (V.tensorPower n).isometry = (φ.tensorPower n).state := by
  apply State.ext
  rw [POVM.isometryLiftState_matrix,pureCopies,pureCopies,tensorLiftMatrix,
    PureVector.state_matrix,PureVector.state_matrix,
    ← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,h]

theorem compressPureTest {H n : ℕ} (E : POVM (Fin H) (TensorPower J n))
    (V : ReferenceIsometry I J) (ψ : PureVector I) (φ : PureVector J)
    (h : V.matrix *ᵥ ψ.amp = φ.amp) (i : Fin H) :
    ((ψ.tensorPower n).state.matrix * (E.compressByIsometry (V.tensorPower n).matrix
      (V.tensorPower n).isometry).effects i).trace.re =
      ((φ.tensorPower n).state.matrix * E.effects i).trace.re := by
  have hh := E.compressByIsometry_prob_eq (ψ.tensorPower n).state (V.tensorPower n).matrix
    (V.tensorPower n).isometry i
  rw [tensorLiftPure V ψ φ h,POVM.prob_eq_trace_re,POVM.prob_eq_trace_re] at hh
  exact hh

end
end TrimmedKeyl487
