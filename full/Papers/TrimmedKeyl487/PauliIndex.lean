import Papers.TrimmedKeyl487.PauliTensor

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}

def bitIndex (n : ℕ) : Fin (2^n) ≃ (Fin n → Fin 2) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def pauliWord (w : Fin n → Fin 4) : CMatrix (Fin (2^n)) :=
  (pauliTensor w).submatrix (bitIndex n) (bitIndex n)

theorem traceIndex {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I) (A : CMatrix I) :
    (A.submatrix e e).trace = A.trace := e.sum_comp (fun i => A i i)

theorem pauliWordHerm (w : Fin n → Fin 4) : (pauliWord w).IsHermitian :=
  (pauliTensorHerm w).submatrix _

theorem pauliWordSquared (w : Fin n → Fin 4) : pauliWord w * pauliWord w = 1 := by
  rw [pauliWord,submatrix_mul_equiv,pauliTensorSquared,submatrix_one_equiv]

theorem pauliWordTrace {w : Fin n → Fin 4} (hw : ∃ i, w i ≠ 0) :
    (pauliWord w).trace = 0 := by rw [pauliWord,traceIndex,pauliTensorTrace hw]

theorem pauliWordNorm (w : Fin n → Fin 4) : ‖pauliWord w‖ = 1 := by
  have he : ‖star (pauliWord w) * pauliWord w‖ = ‖pauliWord w‖ * ‖pauliWord w‖ :=
    CStarRing.norm_star_mul_self
  rw [show star (pauliWord w) = pauliWord w from (pauliWordHerm w).eq,
    pauliWordSquared,norm_one] at he
  nlinarith [norm_nonneg (pauliWord w)]

end
end TrimmedKeyl487
