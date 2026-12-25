import Papers.TrimmedKeyl487.SymmetricPlane

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem symmetricPlaneTrace (n : ℕ) (hj : Jᴴ * J = 1) :
    (symmetricPlane n (J * Jᴴ)).trace = ((n+b-1).choose n : ℂ) := by
  rw [symmetricImage,trace_mul_cycle,wordMatrixIso _ hj,Matrix.one_mul,
    symmetricProjectionMatrix_trace_eq_profile_card,tensorPowerProfile_card_eq_choose,Fintype.card_fin]

theorem symmetricPlaneRank (n : ℕ) (hj : Jᴴ * J = 1) :
    (symmetricPlane n (J * Jᴴ)).rank = (n+b-1).choose n := by
  have he := (symmetricPlaneProjector n hj).2
  have hi : IsIdempotentElem (symmetricPlane n (J * Jᴴ)).toLin' := by
    have hm := congrArg Matrix.toLin' he
    rw [Matrix.toLin'_mul] at hm
    exact hm
  have ht := symmetricPlaneTrace n hj
  rw [← Matrix.trace_toLin'_eq,(LinearMap.IsIdempotentElem.isProj_range _ hi).trace] at ht
  exact Nat.cast_injective (R:=ℂ) ht

end
end TrimmedKeyl487
