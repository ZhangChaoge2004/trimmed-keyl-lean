import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TrimmedKeyl487
noncomputable section

def trimCost : ℝ :=
  (1/10000:ℝ) * Real.log (Real.exp 1 * (1+1/10000) / (1/10000))

theorem trimCostFormula : trimCost = (1/10000:ℝ) * (1+Real.log 10001) := by
  unfold trimCost
  rw [show Real.exp 1 * (1+1/10000) / (1/10000) = Real.exp 1 * 10001 by ring,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp]

theorem trimCostBounds : trimCost < 11/10000 ∧ (11/10000:ℝ) < 1/128 := by
  have hb : Real.log 10001 < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hl : (27/10:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hg := pow_lt_pow_left₀ hl (by norm_num) (by decide : (10:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at hg
    norm_num at hg
    linarith
  rw [trimCostFormula]
  constructor <;> linarith

theorem chooseTrim (k h : ℕ) :
    ((k+h).choose h : ℝ) ≤ (1/10000+1:ℝ)^k * 10001^h := by
  have hw : (1/10000:ℝ)^h * ((k+h).choose h:ℝ) ≤ (1/10000+1:ℝ)^(k+h) := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using
      (Finset.single_le_sum (s := Finset.range (k+h+1))
        (f := fun j => (1/10000:ℝ)^j * 1^(k+h-j) * ((k+h).choose j:ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (show h < k+h+1 by omega)))
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (1/10000:ℝ)^h)]
  refine hw.trans_eq ?_
  rw [pow_add,mul_left_comm,← mul_pow]
  norm_num

end
end TrimmedKeyl487
