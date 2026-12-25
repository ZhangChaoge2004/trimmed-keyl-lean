import QIT.Util.TensorPower
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator

namespace TrimmedKeyl487

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def leftWire (κ : Type) [Fintype κ] [DecidableEq κ] :
    CMatrix ι →+* CMatrix (ι × κ) where
  toFun A := A ⊗ₖ (1 : CMatrix κ)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by
    simpa only [one_mul] using mul_kronecker_mul A B (1 : CMatrix κ) (1 : CMatrix κ)

private def rightWire (ι : Type) [Fintype ι] [DecidableEq ι] :
    CMatrix κ →+* CMatrix (ι × κ) where
  toFun A := (1 : CMatrix ι) ⊗ₖ A
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by
    simpa only [one_mul] using mul_kronecker_mul (1 : CMatrix ι) (1 : CMatrix ι) A B

/-- 分别作用在两个寄存器上的算子之和的指数。 -/
theorem expWireSum (A : CMatrix ι) (B : CMatrix κ) :
    exp (A ⊗ₖ (1 : CMatrix κ) + (1 : CMatrix ι) ⊗ₖ B) = exp A ⊗ₖ exp B := by
  have ha : Continuous (leftWire (ι := ι) κ) := by
    apply continuous_matrix
    intro x y
    change Continuous (fun M : CMatrix ι => M x.1 y.1 * (1 : CMatrix κ) x.2 y.2)
    refine Continuous.mul ?_ continuous_const
    exact continuous_apply_apply _ _
  have hb : Continuous (rightWire (κ := κ) ι) := by
    apply continuous_matrix
    intro x y
    change Continuous (fun M : CMatrix κ => (1 : CMatrix ι) x.1 y.1 * M x.2 y.2)
    refine Continuous.mul continuous_const ?_
    exact continuous_apply_apply _ _
  have h : Commute (A ⊗ₖ (1 : CMatrix κ)) ((1 : CMatrix ι) ⊗ₖ B) := by
    show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  rw [Matrix.exp_add_of_commute _ _ h]
  change exp (leftWire κ A) * exp (rightWire ι B) = _
  refine (congrArg₂ (· * ·) (NormedSpace.map_exp (leftWire κ) ha A).symm
    (NormedSpace.map_exp (rightWire ι) hb B).symm).trans ?_
  change (exp A ⊗ₖ (1 : CMatrix κ)) * ((1 : CMatrix ι) ⊗ₖ exp B) = _
  rw [← mul_kronecker_mul, mul_one, one_mul]

/-- 首个槽位加上其余槽位，零份时生成元为零。 -/
def copyGenerator (A : CMatrix ι) : (n : ℕ) → CMatrix (TensorPower ι n)
  | 0 => 0
  | n + 1 => A ⊗ₖ (1 : CMatrix (TensorPower ι n)) + (1 : CMatrix ι) ⊗ₖ copyGenerator A n

theorem expCopyGenerator (A : CMatrix ι) (t : ℝ) :
    ∀ n : ℕ, exp (t • copyGenerator A n) = tensorPowMatrix (exp (t • A)) n
  | 0 => by rw [copyGenerator, smul_zero, exp_zero, tensorPowMatrix_zero]
  | n + 1 => by
    change exp (t • (A ⊗ₖ (1 : CMatrix (TensorPower ι n)) +
        (1 : CMatrix ι) ⊗ₖ copyGenerator A n)) =
      exp (t • A) ⊗ₖ tensorPowMatrix (exp (t • A)) n
    rw [smul_add, ← smul_kronecker, ← kronecker_smul, expWireSum, expCopyGenerator A t n]

theorem traceCopies (A : CMatrix ι) :
    ∀ n : ℕ, (tensorPowMatrix A n).trace = A.trace ^ n
  | 0 => by
    rw [tensorPowMatrix_zero, Matrix.trace_one, QIT.tensorPower_card, pow_zero, pow_zero,
      Nat.cast_one]
  | n + 1 => by
    change (A ⊗ₖ tensorPowMatrix A n).trace = _
    rw [trace_kronecker, traceCopies A n, pow_succ']

theorem densityCopies {ρ : CMatrix ι} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (n : ℕ) :
    (tensorPowMatrix ρ n).PosSemidef ∧ (tensorPowMatrix ρ n).trace = 1 := by
  exact ⟨tensorPowMatrix_posSemidef hp n, by rw [traceCopies, ht, one_pow]⟩

/-- 正文 U208。保留乘法次序，单副本输入与查询无须对易。 -/
theorem traceExpCopies (ρ A : CMatrix ι) (t : ℝ) (n : ℕ) :
    (tensorPowMatrix ρ n * exp (t • copyGenerator A n)).trace =
      (ρ * exp (t • A)).trace ^ n := by
  rw [expCopyGenerator, ← tensorPowMatrix_mul, traceCopies]

theorem realTraceExpCopies {ρ A : CMatrix ι} (hρ : ρ.IsHermitian) (hA : A.IsHermitian)
    (t : ℝ) (n : ℕ) :
    (tensorPowMatrix ρ n * exp (t • copyGenerator A n)).trace.re =
      (ρ * exp (t • A)).trace.re ^ n := by
  have he : (exp (t • A)).IsHermitian := (hA.smul (show IsSelfAdjoint t from rfl)).exp
  have hr : ((ρ * exp (t • A)).trace.re : ℂ) = (ρ * exp (t • A)).trace := by
    apply Complex.conj_eq_iff_re.mp
    change star _ = _
    rw [← trace_conjTranspose, conjTranspose_mul, he.eq, hρ.eq, trace_mul_comm]
  rw [traceExpCopies]
  exact congrArg Complex.re ((Complex.ofReal_pow _ n).trans (congrArg (· ^ n) hr)).symm

end
end TrimmedKeyl487
