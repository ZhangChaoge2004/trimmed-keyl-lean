import Papers.TrimmedKeyl487.Permutation
import QIT.States.Geometry.FuchsVdG
import QIT.HypothesisTesting.Basic

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem pureCopies (ψ : PureVector ι) (n : ℕ) :
    (ψ.tensorPower n).state.matrix = tensorPowMatrix ψ.state.matrix n := by
  rw [ψ.tensorPower_state]
  ext x y
  rw [QIT.State.tensorPower_matrix_apply,copiesEntry]

theorem overlapProd (ψ φ : PureVector ι) (v w : PureVector κ) :
    (ψ.prod v).overlap (φ.prod w) = ψ.overlap φ * v.overlap w := by
  rw [PureVector.overlap,Fintype.sum_prod_type,PureVector.overlap,PureVector.overlap,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PureVector.prod_amp,PureVector.prod_amp,star_mul]
  ring

theorem overlapCopies (ψ φ : PureVector ι) (n : ℕ) :
    (ψ.tensorPower n).overlap (φ.tensorPower n) = (ψ.overlap φ)^n := by
  induction n with
  | zero =>
    rw [PureVector.overlap,pow_zero]
    change (∑ _ : PUnit, star (1:ℂ) * 1) = 1
    simp
  | succ n ih =>
    exact (overlapProd ψ φ (ψ.tensorPower n) (φ.tensorPower n)).trans
      (by rw [ih,pow_succ'])

theorem pureHelstrom (ψ φ : PureVector ι) (n : ℕ)
    (T : BinaryHypothesisTest (TensorPower ι n)) :
    (1 - Real.sqrt (1 - ψ.overlapSq φ ^ n))/2 ≤
      (1 - (((tensorPowMatrix ψ.state.matrix n - tensorPowMatrix φ.state.matrix n) *
        T.acceptRhoEffect).trace).re)/2 := by
  have ht := BinaryHypothesisTest.helstrom_equalPriorError_lower_bound T
    (ψ.tensorPower n).state (φ.tensorPower n).state
  have hd := PureVector.normalizedTraceDistance_le_sqrt_one_sub_overlapSq
    (ψ.tensorPower n) (φ.tensorPower n)
  rw [BinaryHypothesisTest.equalPriorError_eq_half_one_sub_score,pureCopies,pureCopies] at ht
  rw [PureVector.overlapSq,overlapCopies,map_pow,← PureVector.overlapSq] at hd
  linarith only [ht,hd]

end
end TrimmedKeyl487
