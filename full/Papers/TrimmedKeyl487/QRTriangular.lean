import Papers.TrimmedKeyl487.QRDiagonal

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

theorem qrTriangular (M : CMatrix (Fin d)) : (qrR M).IsUpperTriangular := by
  intro i j hij
  rw [qrEntry,gramSchmidtNormed,inner_smul_left,
    gramSchmidt_inv_triangular ℂ _ (show j < i from hij),mul_zero]

def qrPositive (R : CMatrix (Fin d)) : Prop :=
  ∀ i, ∃ r : ℝ, 0 < r ∧ R i i = (r:ℂ)

theorem qrRPositive (ha : IsUnit A) : qrPositive (qrR A) :=
  fun i => ⟨_,norm_pos_iff.mpr (qrResidualNe ha i),qrDiagonal ha i⟩

end
end TrimmedKeyl487
