import Papers.TrimmedKeyl487.ExcitationCut

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n h : ℕ}

def lowProjector (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    CMatrix (TensorPower (Option α) n) :=
  excitationCut α n h * symmetricProjectionMatrix (a := Option α) n

theorem lowSelf : (lowProjector α n h)ᴴ = lowProjector α n h := by
  rw [lowProjector,conjTranspose_mul,cutSelf,symmetricProjectionMatrix_conjTranspose,cutCommute]

theorem lowIdem : lowProjector α n h * lowProjector α n h = lowProjector α n h := by
  rw [lowProjector,← mul_assoc, mul_assoc (excitationCut α n h),← cutCommute,
    ← mul_assoc,cutIdem,mul_assoc,symmetricProjectionMatrix_idempotent]

theorem lowFixed (v : TensorPower (Option α) n → ℂ) :
    lowProjector α n h *ᵥ v = v ↔ v ∈ symmetricSubspace (a := Option α) n ∧
      ∀ w : TensorPower (Option α) n, h < excitationCount (α := α) n w → v w = 0 := by
  rw [mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self]
  constructor
  · intro he
    constructor
    · rw [← he,mulVec_mulVec,lowProjector,← mul_assoc,← cutCommute,mul_assoc,
        symmetricProjectionMatrix_idempotent]
    · intro w hw
      rw [← he,lowProjector,← mulVec_mulVec,excitationCutAction,ite_eq_right (not_le.mpr hw)]
  · rintro ⟨hs,hv⟩
    rw [lowProjector,← mulVec_mulVec,hs]
    funext w
    rw [excitationCutAction]
    split
    · rfl
    · exact (hv w (by omega)).symm

end
end TrimmedKeyl487
