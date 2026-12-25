import Papers.TrimmedKeyl487.PauliSplit

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}
variable (e : Fin s ⊕ Fin t ≃ Fin n)

def supportState (ρ : State (Fin (2^n))) : State (Fin (2^s)) :=
  (ρ.reindex (supportIndex e)).marginalA

theorem supportedRead (ρ : State (Fin (2^n))) {w : Fin n → Fin 4} (hs : supportedWord e w) :
    (ρ.matrix * pauliWord w).trace =
      ((supportState e ρ).matrix * pauliWord (keptWord e w)).trace := by
  rw [← traceIndex (supportIndex e).symm,← Matrix.submatrix_mul_equiv _ _ _ (supportIndex e).symm,
    supportedPauli e hs,QIT.trace_mul_kronecker_one_right_eq_partialTraceB]
  rfl

theorem supportedBudget {w : Fin n → Fin 4} (hs : supportedWord e w)
    (hw : ∃ i, w i ≠ 0) :
    ((centered (pauliWord (keptWord e w)))ᴴ * centered (pauliWord (keptWord e w))).trace.re =
      (2:ℝ)^s := pauliBudget (keptNonidentity e hs hw)

end
end TrimmedKeyl487
