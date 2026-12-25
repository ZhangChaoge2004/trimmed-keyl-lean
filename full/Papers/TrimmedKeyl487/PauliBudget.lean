import Papers.TrimmedKeyl487.PauliIndex
import Papers.TrimmedKeyl487.CommonTarget

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}

theorem pauliBudget {w : Fin n → Fin 4} (hw : ∃ i, w i ≠ 0) :
    ((centered (pauliWord w))ᴴ * centered (pauliWord w)).trace.re = (2:ℝ)^n := by
  have he : centered (pauliWord w) = pauliWord w := by simp [centered,pauliWordTrace hw]
  rw [he,(pauliWordHerm w).eq,pauliWordSquared,trace_one,Fintype.card_fin,Complex.natCast_re]
  norm_cast

theorem identityBudget {w : Fin n → Fin 4} (hw : ∀ i, w i = 0) :
    pauliWord w = 1 ∧ centered (pauliWord w) = 0 := by
  have he : pauliWord w = 1 := by rw [pauliWord,pauliTensorIdentity hw,submatrix_one_equiv]
  rw [he,centered,trace_one,Fintype.card_fin,div_self (by positivity),one_smul,sub_self]
  exact ⟨rfl,rfl⟩

theorem pauliListValid {M : ℕ} (w : Fin M → Fin n → Fin 4) :
    validList ((2:ℝ)^n) (fun i => pauliWord (w i)) := by
  intro i
  refine ⟨pauliWordHerm _,(pauliWordNorm _).le,?_⟩
  change ((centered (pauliWord (w i)))ᴴ * centered (pauliWord (w i))).trace.re ≤ (2:ℝ)^n
  by_cases hw : ∃ j, w i j ≠ 0
  · exact (pauliBudget hw).le
  push Not at hw
  rw [(identityBudget hw).2,Matrix.mul_zero,trace_zero,Complex.zero_re]
  positivity

end
end TrimmedKeyl487
