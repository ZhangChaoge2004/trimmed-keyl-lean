import Papers.TrimmedKeyl487.ComplexMatNorm
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian

open Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def offBlock (A : Matrix I J ℂ) : Matrix (J ⊕ I) (J ⊕ I) ℂ := fromBlocks 0 Aᴴ A 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem offHermitian (A : Matrix I J ℂ) : (offBlock A).IsHermitian := by
  simp only [IsHermitian,offBlock,fromBlocks_conjTranspose,conjTranspose_zero,
    conjTranspose_conjTranspose]

omit [DecidableEq I] [DecidableEq J] in
theorem offTrace (A : Matrix I J ℂ) : (offBlock A).trace = 0 := by
  simp [offBlock,trace,Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq J] in
theorem offSquareTrace (A : Matrix I J ℂ) :
    (offBlock A * offBlock A).trace = 2 * (Aᴴ * A).trace := by
  rw [offBlock,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  have h (B : Matrix J J ℂ) (C : Matrix I I ℂ) :
      (fromBlocks B (0 : Matrix J I ℂ) 0 C).trace = B.trace + C.trace := by
    simp [trace,Fintype.sum_sum_type]
  rw [h,trace_mul_comm A Aᴴ,two_mul]

theorem offNorm (A : Matrix I J ℂ) : ‖offBlock A‖ = ‖A‖ := by
  apply le_antisymm
  · refine opBoundSq _ (norm_nonneg _) fun x => ?_
    have hl := mulVecSq Aᴴ (x ∘ Sum.inr)
    have hr := mulVecSq A (x ∘ Sum.inl)
    rw [Matrix.l2_opNorm_conjTranspose] at hl
    simp only [offBlock,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add]
    exact (add_le_add hl hr).trans_eq (add_comm _ _)
  · refine opBoundSq _ (norm_nonneg _) fun x => ?_
    have h := mulVecSq (offBlock A) (Sum.elim x 0)
    have hz : Aᴴ *ᵥ (fun _ : I => (0:ℂ)) = 0 := Matrix.mulVec_zero _
    simpa [offBlock,fromBlocks_mulVec,Fintype.sum_sum_type,Function.comp_def,hz] using h

end
end TrimmedKeyl487
