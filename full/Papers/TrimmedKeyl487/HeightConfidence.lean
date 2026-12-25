import Papers.TrimmedKeyl487.UntrimmedTail

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

def heightFailure (k : ℕ) : ℝ := (1/(k:ℝ))^(k^3)

theorem heightFailureRange {k : ℕ} (hk : 9 ≤ k) :
    0 < heightFailure k ∧ heightFailure k < 1 := by
  have hk' : (9:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < k := by omega
  unfold heightFailure
  exact ⟨by positivity,pow_lt_one₀ (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith)
    (by positivity)⟩

theorem heightFailureLog (k : ℕ) :
    Real.log (1 / heightFailure k) = (k:ℝ)^3 * Real.log k := by
  rw [heightFailure,one_div,one_div,Real.log_inv,Real.log_pow,Real.log_inv]
  push_cast
  ring

theorem heightFailureBound {k : ℕ} (hk : 9 ≤ k) :
    heightBase (k^4) (k^3) ^ (k^3) ≤ heightFailure k := by
  have hk' : (9:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < k := by omega
  apply pow_le_pow_left₀ (heightBaseNonneg _ _)
  unfold heightBase
  push_cast
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hb : Real.exp 1 ^ 2 ≤ (k:ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le he 2).trans (by linarith)
  field_simp
  exact hb

end
end TrimmedKeyl487
