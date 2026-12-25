import Papers.TrimmedKeyl487.SymmetricDimension

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n h : ℕ}

def excitationCut (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    CMatrix (TensorPower (Option α) n) :=
  diagonal fun x => if excitationCount (α := α) n x ≤ h then 1 else 0

theorem cutSelf : (excitationCut α n h)ᴴ = excitationCut α n h := by
  rw [excitationCut,diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split <;> simp

theorem cutIdem : excitationCut α n h * excitationCut α n h = excitationCut α n h := by
  rw [excitationCut,diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

theorem cutCommute : excitationCut α n h * symmetricProjectionMatrix (a := Option α) n =
    symmetricProjectionMatrix (a := Option α) n * excitationCut α n h := by
  ext x y
  rw [excitationCut,diagonal_mul,mul_diagonal]
  by_cases he : tensorPowerTypeProfile (a := Option α) n x = tensorPowerTypeProfile (a := Option α) n y
  · unfold excitationCount
    rw [he,mul_comm]
  · rw [symmetricProjectionMatrix_apply,symmetricProjection_basisDelta_eq_zero_of_typeProfile_ne
      (a := Option α) x y he,mul_zero,zero_mul]

theorem excitationCutAction (f : TensorPower (Option α) n → ℂ) (x : TensorPower (Option α) n) :
    (excitationCut α n h *ᵥ f) x =
      if excitationCount (α := α) n x ≤ h then f x else 0 := by
  simp [excitationCut,mulVec,dotProduct,diagonal_apply,ite_mul]

end
end TrimmedKeyl487
