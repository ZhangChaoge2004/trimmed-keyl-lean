import Papers.TrimmedKeyl487.SymmRow
import Papers.TrimmedKeyl487.WordMatrix

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} {J : Matrix (Fin d) (Fin b) ℂ}

theorem wordSymmetry (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) :
    symmetricProjectionMatrix (a:=Fin d) n * wordMatrix n J =
      wordMatrix n J * symmetricProjectionMatrix (a:=Fin b) n := by
  rw [symmetricProjectionMatrix_eq_perm_average,symmetricProjectionMatrix_eq_perm_average,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [placeAction,inv_inv] using wordMatrixPlace σ⁻¹ J

def symmetricPlane (n : ℕ) (P : CMatrix (Fin d)) :=
  tensorPowMatrix P n * symmetricProjectionMatrix (a:=Fin d) n

theorem symmetricImage (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) :
    symmetricPlane n (J * Jᴴ) =
      wordMatrix n J * symmetricProjectionMatrix (a:=Fin b) n * (wordMatrix n J)ᴴ := by
  rw [symmetricPlane,← (symmetricCopies _ _).eq,wordMatrixProjector,← Matrix.mul_assoc,wordSymmetry]

end
end TrimmedKeyl487
