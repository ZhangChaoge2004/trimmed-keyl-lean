import Papers.TrimmedKeyl487.PauliLetter

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}

def pauliTensor (w : Fin n → Fin 4) : CMatrix (Fin n → Fin 2) :=
  factorMatrix (fun i => pauliLetter (w i))

theorem pauliTensorHerm (w : Fin n → Fin 4) : (pauliTensor w).IsHermitian := by
  simp only [IsHermitian,pauliTensor,factorStar,(pauliHerm _).eq]

theorem pauliTensorSquared (w : Fin n → Fin 4) : pauliTensor w * pauliTensor w = 1 := by
  simp only [pauliTensor,← factorMul,pauliSquared,factorOne]

theorem pauliTensorTrace {w : Fin n → Fin 4} (hw : ∃ i, w i ≠ 0) :
    (pauliTensor w).trace = 0 := by
  obtain ⟨i,hi⟩ := hw
  rw [pauliTensor,factorTrace]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pauliLetterTrace,ite_eq_right hi])

theorem pauliTensorIdentity {w : Fin n → Fin 4} (hw : ∀ i, w i = 0) :
    pauliTensor w = 1 := by
  simp only [pauliTensor,hw,pauliLetter,factorOne]

end
end TrimmedKeyl487
