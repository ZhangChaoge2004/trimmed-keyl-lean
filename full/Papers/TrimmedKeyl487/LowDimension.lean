import Papers.TrimmedKeyl487.LowProjector
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n h : ℕ}

theorem cutProfile (p : TensorPowerProfile (Option α) n) :
    excitationCut α n h * rankOneMatrix (tensorPowerProfileUnitVector p) =
    if profileWeight p ≤ h then rankOneMatrix (tensorPowerProfileUnitVector p) else 0 := by
  ext x y
  rw [excitationCut,diagonal_mul]
  by_cases hx : x ∈ tensorPowerProfileClass (a := Option α) p
  · have hw : excitationCount (α := α) n x = profileWeight p := by
      unfold excitationCount profileWeight
      rw [(mem_tensorPowerProfileClass (a := Option α) p x).mp hx]
    rw [hw]
    split <;> simp
  · split <;> split <;> simp only [rankOneMatrix_apply,tensorPowerProfileUnitVector_apply,ite_eq_right hx,
      zero_mul,mul_zero,Matrix.zero_apply]

theorem lowTrace (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    (lowProjector α n h).trace = (Fintype.card (LowProfile α n h) : ℂ) := by
  rw [lowProjector,symmetricProjectionMatrix_eq_sum_rankOne_profileUnitVector,Matrix.mul_sum,
    Matrix.trace_sum]
  simp_rw [cutProfile,apply_ite Matrix.trace,tensorPowerProfileUnitVector_trace_rankOne_eq_one,
    Matrix.trace_zero]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype]

theorem lowRank (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    (lowProjector α n h).rank = Fintype.card (LowProfile α n h) := by
  let P := lowProjector α n h
  have hi : IsIdempotentElem P.toLin' := by
    have hm := congrArg Matrix.toLin' (show P * P = P from lowIdem)
    rw [Matrix.toLin'_mul] at hm
    exact hm
  have ht := (LinearMap.IsIdempotentElem.isProj_range P.toLin' hi).trace
  rw [Matrix.trace_toLin'_eq,show P = lowProjector α n h from rfl,lowTrace] at ht
  exact (Nat.cast_injective (R := ℂ) ht).symm

theorem lowRankBound (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    (lowProjector α n h).rank ≤ (Fintype.card α+h).choose h := by
  rw [lowRank]
  exact lowProfileCard α n h

end
end TrimmedKeyl487
