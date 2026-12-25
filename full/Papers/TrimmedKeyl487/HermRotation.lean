import Papers.TrimmedKeyl487.HermCoordinates

open QIT Matrix
open scoped Matrix.Norms.Operator RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def hermProjection : CMatrix (Fin m) →ₗ[ℝ] HermCoords m where
  toFun := hermRead
  map_add' A B := by
    ext ⟨i,j⟩
    simp only [hermRead,WithLp.ofLp_toLp,PiLp.add_apply,Matrix.add_apply,
      Complex.add_re,Complex.add_im]
    split_ifs <;> ring
  map_smul' c A := by
    ext ⟨i,j⟩
    simp only [hermRead,WithLp.ofLp_toLp,PiLp.smul_apply,Matrix.smul_apply,
      RingHom.id_apply,smul_eq_mul,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    split_ifs <;> ring

def hermChange (U : Rotation m) : HermCoords m →ₗ[ℝ] HermCoords m where
  toFun x := hermProjection (U.val * hermOf x * U.valᴴ)
  map_add' x y := by rw [map_add,Matrix.mul_add,Matrix.add_mul,map_add]
  map_smul' c x := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl

theorem hermChangeMatrix (U : Rotation m) (x : HermCoords m) :
    hermOf (hermChange U x) = U.val * hermOf x * U.valᴴ := by
  apply hermOfRead
  rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    (hermOfStar x).eq,Matrix.mul_assoc]

theorem hermChangeNorm (U : Rotation m) (x : HermCoords m) :
    ‖hermChange U x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← hermSquare,← hermSquare,hermChangeMatrix]
  rw [Matrix.mul_assoc (U.val * hermOf x),← Matrix.mul_assoc U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ,rotationIso,Matrix.one_mul,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,rotationIso,Matrix.one_mul]

def hermRotation (U : Rotation m) : HermCoords m ≃ₗᵢ[ℝ] HermCoords m :=
  LinearIsometry.toLinearIsometryEquiv
    (⟨hermChange U,hermChangeNorm U⟩ : HermCoords m →ₗᵢ[ℝ] HermCoords m) rfl

theorem hermRotated (U : Rotation m) (x : HermCoords m) :
    hermOf (hermRotation U x) = U.val * hermOf x * U.valᴴ :=
  hermChangeMatrix U x

end
end TrimmedKeyl487
