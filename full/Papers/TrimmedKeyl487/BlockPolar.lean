import Papers.TrimmedKeyl487.TopHaar
import QIT.States.Purification.GramFactorization
import QIT.States.TraceNorm.Distance

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

theorem squareRefUnitary (V : ReferenceIsometry (Fin f) (Fin f)) :
    V.matrixᵀ ∈ unitary (CMatrix (Fin f)) := by
  have hu : V.matrix * V.matrixᴴ = 1 := _root_.mul_eq_one_comm.mp V.isometry
  have he : (V.matrixᵀ)ᴴ * V.matrixᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,← transpose_mul,hu,transpose_one]
  exact ⟨he,_root_.mul_eq_one_comm.mp he⟩

theorem blockPolar (W : CMatrix (Fin f)) :
    ∃ U : Rotation f, U.valᴴ * W = psdSqrt (Wᴴ * W) := by
  let T := psdSqrt (Wᴴ * W)
  have ht : Tᴴ = T := (psdSqrt_isHermitian _).eq
  have hg : T * Tᴴ = Wᴴ * Wᴴᴴ := by
    rw [ht,conjTranspose_conjTranspose]
    exact psdSqrt_mul_self_of_posSemidef (posSemidef_conjTranspose_mul_self W)
  obtain ⟨V,hv⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    T Wᴴ hg le_rfl
  let L : Rotation f := ⟨V.matrixᵀ,squareRefUnitary V⟩
  have hw : W = L.valᴴ * T := by
    have h := congrArg Matrix.conjTranspose hv
    rw [conjTranspose_conjTranspose,conjTranspose_mul,ht] at h
    exact h
  refine ⟨L⁻¹,?_⟩
  change L.valᴴᴴ * W = T
  have he : L.val * L.valᴴ = 1 := L.property.2
  rw [conjTranspose_conjTranspose,hw,← Matrix.mul_assoc,he,Matrix.one_mul]

end
end TrimmedKeyl487
