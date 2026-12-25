import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487
variable {δ ε : ℝ} {N : ℕ}

theorem logNineEighths :
    (107:ℝ)/1000 < Real.log (9/8) / Real.log 3 ∧ Real.log (9/8) / Real.log 3 ≤ 1/2 := by
  have h : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  rw [Real.log_div (by norm_num : (9:ℝ) ≠ 0) (by norm_num),
    show (9:ℝ) = 3^2 by norm_num,show (8:ℝ) = 2^3 by norm_num,
    Real.log_pow,Real.log_pow,lt_div_iff₀ h,div_le_iff₀ h]
  push_cast
  constructor <;> linarith [Real.log_three_gt_d9,Real.log_three_lt_d9,Real.log_two_gt_d9,
    Real.log_two_lt_d9]

theorem logConfidence (hd : 0 < δ) (hu : δ ≤ 1/3) :
    Real.log (9/8) / Real.log 3 ≤ Real.log (1/(4*δ*(1-δ))) / Real.log (1/δ) := by
  have hδ : 0 < 1-δ := by linarith
  have h3 : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hD : Real.log 3 ≤ Real.log (1/δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 3*δ by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ)/2*(1-δ) by positivity)
  have he : Real.log (1/(4*δ*(1-δ))) =
      Real.log (9/8) - Real.log (3*δ) - Real.log (3/2*(1-δ)) := by
    rw [← Real.log_div (by norm_num) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hh : Real.log (1/δ) - Real.log 3 = -Real.log (3*δ) := by
    rw [one_div,Real.log_inv,Real.log_mul (by norm_num) hd.ne']
    ring
  rw [le_div_iff₀ (h3.trans_le hD)]
  have hs := mul_le_mul_of_nonneg_right logNineEighths.2 (sub_nonneg.mpr hD)
  rw [mul_sub,div_mul_cancel₀ _ h3.ne'] at hs
  linarith only [hh,hs,h1,h2,he]

theorem logOverlap (he : 0 < ε) (hs : ε ≤ 1/1024) :
    0 < -2 * Real.log (1-8*ε^2) ∧ -2 * Real.log (1-8*ε^2) ≤ 32*ε^2 := by
  have hx : 1/2 ≤ 1-8*ε^2 := by nlinarith [mul_self_le_mul_self he.le hs]
  have hp : 0 < 1-8*ε^2 := by linarith
  have hl := Real.log_neg hp (by nlinarith)
  refine ⟨by linarith,?_⟩
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have hi : (1-8*ε^2)⁻¹ ≤ 1 + 16*ε^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg ε)]
  linarith only [ht,hi]

end TrimmedKeyl487
