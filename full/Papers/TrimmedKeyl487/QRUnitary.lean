import Papers.TrimmedKeyl487.QRColumns

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrQ (M : CMatrix (Fin d)) : CMatrix (Fin d) :=
  fun i j => (gramSchmidtNormed ℂ (qrColumns M) j).ofLp i

theorem qrQLeft (ha : IsUnit A) : (qrQ A)ᴴ * qrQ A = 1 := by
  ext i j
  have hm := orthonormal_iff_ite.mp (qrOrtho ha) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hm
  rw [one_apply]
  exact hm

theorem qrQRight (ha : IsUnit A) : qrQ A * (qrQ A)ᴴ = 1 :=
  _root_.mul_eq_one_comm.mp (qrQLeft ha)

theorem qrUnitary (ha : IsUnit A) : qrQ A ∈ unitary (CMatrix (Fin d)) :=
  Unitary.mem_iff.mpr ⟨qrQLeft ha,qrQRight ha⟩

end
end TrimmedKeyl487
