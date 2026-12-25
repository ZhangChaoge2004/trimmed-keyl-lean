import Papers.TrimmedKeyl487.RateDiagram
import Papers.TrimmedKeyl487.TailSmall

namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def exampleP (m : ℕ) : ℝ := Real.log 6 / (1/(m:ℝ))^2

theorem examplePrecision (hm : 1024 ≤ m) :
    (m:ℝ)^2 ≤ exampleP m ∧ exampleP m ≤ 6*(m:ℝ)^2 := by
  have hx : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : exampleP m = Real.log 6 * (m:ℝ)^2 := by unfold exampleP; field_simp
  have h1 := (logSixBound (a:=1) (δ:=1/3) le_rfl (by norm_num) le_rfl).1
  rw [he]
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) h1,mul_le_mul_of_nonneg_right
    (Real.log_le_self (by norm_num : (0:ℝ) ≤ 6)) (sq_nonneg _)⟩

theorem exampleRankLarge (hm : 1024 ≤ m) :
    criticalRank 1 (exampleP m) < (↑(m^2:ℕ):ℝ) := by
  have hx : 1024 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hl,hu⟩ := examplePrecision hm
  have hp : 0 < exampleP m := by nlinarith
  have hu0 : 0 ≤ criticalRank 1 (exampleP m) := by unfold criticalRank; positivity
  push_cast
  rw [← pow_lt_pow_iff_left₀ hu0 (sq_nonneg _) (by decide : 3 ≠ 0),
    criticalCubed zero_le_one hp.le,one_mul]
  have h2 : 1024 ≤ (m:ℝ)^2 := by nlinarith
  have hb : 6 < ((m:ℝ)^2)^2 := by nlinarith
  exact hu.trans_lt (by rw [pow_succ]; exact mul_lt_mul_of_pos_right hb (by linarith))

theorem exampleParameters (hm : 1024 ≤ m) :
    2 ≤ m^2 ∧ 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1/1024 ∧
    Real.log (2*(↑(1:ℕ):ℝ)) ≤ (1/9:ℝ)*(↑(m^2:ℕ):ℝ)*min (↑(m^2:ℕ):ℝ) 1 := by
  have h2 : 1024 ≤ m^2 := by nlinarith
  have h3 : 1024 ≤ (↑(m^2:ℕ):ℝ) := by exact_mod_cast h2
  have h4 : 1024 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨by omega,one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) h4,?_⟩
  rw [min_eq_right (by linarith : (1:ℝ) ≤ (↑(m^2:ℕ):ℝ)),Nat.cast_one,mul_one,mul_one]
  linarith [Real.log_two_lt_d9]

end
end TrimmedKeyl487
