import Papers.TrimmedKeyl487.Model
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrColumns (M : CMatrix (Fin d)) (i : Fin d) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (M.col i)

theorem qrIndependent (ha : IsUnit A) : LinearIndependent ℂ (qrColumns A) := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  exact (Matrix.linearIndependent_cols_iff_isUnit.mpr ha).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)

theorem qrResidualNe (ha : IsUnit A) (i : Fin d) :
    gramSchmidt ℂ (qrColumns A) i ≠ 0 :=
  gramSchmidt_ne_zero i (qrIndependent ha)

theorem qrOrtho (ha : IsUnit A) :
    Orthonormal ℂ (gramSchmidtNormed ℂ (qrColumns A)) :=
  gramSchmidtNormed_orthonormal (qrIndependent ha)

end
end TrimmedKeyl487
