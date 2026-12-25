import Papers.TrimmedKeyl487.BudgetBranches

namespace TrimmedKeyl487
variable {N q r F L ε : ℝ}

theorem rankBranchConstant (hr : 0 ≤ r) (hf : 0 ≤ F) (hl : 0 < L) (he : 0 < ε)
    (hqr : q ≤ r) (hb : 256 * TKBounds.rate r F L ε ≤ N) (hs : r ≤ (F*L/ε^2)^(1/3:ℝ)) :
    256^2 * r * F * L ≤ N^2 * ε^2 ∧
    128*L*q*F ≤ 128*L*r*F ∧ 128*L*r*F ≤ N^2 * ε^2 / 2 := by
  have h := (div_le_iff₀ he).mp ((budgetBranches hr hf hl he hb).1 hs)
  have hg := mul_self_le_mul_self (by positivity) h
  rw [mul_mul_mul_comm,← sq (Real.sqrt _),Real.sq_sqrt (by positivity)] at hg
  have hu : 256^2 * r * F * L ≤ N^2 * ε^2 := by linarith only [hg]
  exact ⟨hu,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqr (by positivity)) hf,
    by linarith only [hu,show 0 ≤ r*F*L by positivity]⟩

end TrimmedKeyl487
