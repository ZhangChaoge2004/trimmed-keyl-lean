import Papers.TrimmedKeyl487.WordSymmetry

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} {J : Matrix (Fin d) (Fin b) ℂ}

theorem symmetricPlaneProjector (n : ℕ) (hj : Jᴴ * J = 1) :
    (symmetricPlane n (J * Jᴴ)).IsHermitian ∧
      symmetricPlane n (J * Jᴴ) * symmetricPlane n (J * Jᴴ) = symmetricPlane n (J * Jᴴ) := by
  rw [symmetricImage]
  constructor
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      symmetricProjectionMatrix_conjTranspose,Matrix.mul_assoc]
  · let V := wordMatrix n J
    let P := symmetricProjectionMatrix (a:=Fin b) n
    have he : Vᴴ * V = 1 := wordMatrixIso n hj
    have hp : P * P = P := symmetricProjectionMatrix_idempotent n
    change V * P * Vᴴ * (V * P * Vᴴ) = V * P * Vᴴ
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V*P) Vᴴ V,he,Matrix.mul_one,
      Matrix.mul_assoc V P P,hp]

theorem symmetricPlaneFix (n : ℕ) (P : CMatrix (Fin d)) (v : Word d n → ℂ)
    (hp : P * P = P) :
    symmetricPlane n P *ᵥ v = v ↔
      tensorPowMatrix P n *ᵥ v = v ∧ symmetricProjectionMatrix (a:=Fin d) n *ᵥ v = v := by
  constructor
  · intro hv
    constructor
    · calc
        _ = tensorPowMatrix P n *ᵥ (symmetricPlane n P *ᵥ v) := by rw [hv]
        _ = v := by rw [symmetricPlane,mulVec_mulVec,← Matrix.mul_assoc,← tensorPowMatrix_mul,hp]; exact hv
    · calc
        _ = symmetricProjectionMatrix (a:=Fin d) n *ᵥ (symmetricPlane n P *ᵥ v) := by rw [hv]
        _ = v := by
          rw [symmetricPlane,mulVec_mulVec,← Matrix.mul_assoc,(symmetricCopies _ _).eq,
            Matrix.mul_assoc,symmetricProjectionMatrix_idempotent]
          exact hv
  · rintro ⟨h₁,h₂⟩
    rw [symmetricPlane,← mulVec_mulVec,h₂,h₁]

end
end TrimmedKeyl487
