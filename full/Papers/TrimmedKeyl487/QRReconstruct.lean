import Papers.TrimmedKeyl487.QRUnitary

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrR (M : CMatrix (Fin d)) : CMatrix (Fin d) := (qrQ M)ᴴ * M

theorem qrReconstruct (ha : IsUnit A) : qrQ A * qrR A = A := by
  rw [qrR,← Matrix.mul_assoc,qrQRight ha,Matrix.one_mul]

theorem qrEntry (M : CMatrix (Fin d)) (i j : Fin d) :
    qrR M i j = inner ℂ (gramSchmidtNormed ℂ (qrColumns M) i) (qrColumns M j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

end
end TrimmedKeyl487
