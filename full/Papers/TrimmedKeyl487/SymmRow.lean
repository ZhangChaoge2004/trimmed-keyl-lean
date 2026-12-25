import Papers.TrimmedKeyl487.SymmSupport

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem symmRow (d n : ℕ) [NeZero d] :
    schurProjector (rowLabel d n) = symmetricProjectionMatrix (a:=Fin d) n := by
  let P := schurProjector (rowLabel d n)
  let S := symmetricProjectionMatrix (a:=Fin d) n
  have hp : P.IsHermitian := labelHermitian _ _
  have hs : S.IsHermitian := symmetricProjectionMatrix_isHermitian n
  have hpp : P * P = P := labelIdem _ _
  have hss : S * S = S := symmetricProjectionMatrix_idempotent n
  have ht : P.trace = S.trace := rowSymmTrace d n
  have hsp : S * P = P := symmSupport d n
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  apply (posSemidef_conjTranspose_mul_self (P-S)).trace_eq_zero_iff.mp
  rw [conjTranspose_sub,hp.eq,hs.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    hpp,hss,hsp,trace_sub,trace_sub,trace_sub,trace_mul_comm P S,hsp,ht,sub_self]

end
end TrimmedKeyl487
