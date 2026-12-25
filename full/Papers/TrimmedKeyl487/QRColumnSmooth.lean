import Papers.TrimmedKeyl487.QRUnique
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.Matrix

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrColumnLinear (i : Fin d) : CMatrix (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => qrColumns M i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem qrColumnSmooth (i : Fin d) :
    ContDiff ℝ ∞ (fun M : CMatrix (Fin d) => qrColumns M i) :=
  (qrColumnLinear i).contDiff

theorem qrResidualStep (M : CMatrix (Fin d)) (i : Fin d) :
    gramSchmidt ℂ (qrColumns M) i =
      qrColumns M i - ∑ j ∈ Finset.Iio i,
        (inner ℂ (gramSchmidt ℂ (qrColumns M) j) (qrColumns M i) *
          ((‖gramSchmidt ℂ (qrColumns M) j‖ : ℂ)^2)⁻¹) • gramSchmidt ℂ (qrColumns M) j := by
  rw [eq_sub_iff_add_eq]
  simp only [← div_eq_mul_inv]
  exact (gramSchmidt_def'' ℂ (qrColumns M) i).symm

end
end TrimmedKeyl487
