import Papers.TrimmedKeyl487.PauliSupport

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}
variable (e : Fin s ⊕ Fin t ≃ Fin n)

theorem pauliEntry (w : Fin n → Fin 4) (x y : Fin (2^n)) :
    pauliWord w x y = ∏ i, pauliLetter (w i) (bitIndex n x i) (bitIndex n y i) := rfl

theorem splitPauliEntry (w : Fin n → Fin 4) (x y : Fin (2^n)) :
    pauliWord w x y =
      pauliWord (keptWord e w) (supportIndex e x).1 (supportIndex e y).1 *
      pauliWord (outsideWord e w) (supportIndex e x).2 (supportIndex e y).2 := by
  simp only [pauliEntry,keptWord,outsideWord,supportLeft,supportRight]
  rw [← e.prod_comp (fun i => pauliLetter (w i) (bitIndex n x i) (bitIndex n y i)),
    Fintype.prod_sum_type]

theorem splitPauli (w : Fin n → Fin 4) :
    (pauliWord w).submatrix (supportIndex e).symm (supportIndex e).symm =
      Matrix.kronecker (pauliWord (keptWord e w)) (pauliWord (outsideWord e w)) := by
  ext x y
  rw [Matrix.submatrix_apply,splitPauliEntry e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem supportedPauli {w : Fin n → Fin 4} (hs : supportedWord e w) :
    (pauliWord w).submatrix (supportIndex e).symm (supportIndex e).symm =
      Matrix.kronecker (pauliWord (keptWord e w)) (1 : CMatrix (Fin (2^t))) := by
  rw [splitPauli e,(identityBudget (w:=outsideWord e w) hs).1]

end
end TrimmedKeyl487
