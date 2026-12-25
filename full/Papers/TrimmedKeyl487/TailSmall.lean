import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace TrimmedKeyl487
variable {δ L ε : ℝ} {a f R : ℕ}

theorem logSixBound (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    1 ≤ Real.log 6 ∧ Real.log 6 ≤ Real.log (2*a/δ) := by
  have hm : (1:ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · exact (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])
  · exact Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))

theorem tailExponent (he : 0 < ε) (hs : L/ε^2 ≤ f*(R:ℝ)) :
    256*L ≤ (16:ℝ)^2 * (2*f:ℕ) * R * ε^2 / 2 := by
  push_cast
  linarith only [(div_le_iff₀ (sq_pos_of_pos he)).mp hs]

theorem tailSmall (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) (he : 0 < ε)
    (hs : Real.log (2*a/δ)/ε^2 ≤ f*(R:ℝ)) :
    2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * R * ε^2 / 2) ≤ (1/65536)*δ := by
  have hm : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha)
  have hl := (logSixBound ha hd hu).1.trans (logSixBound ha hd hu).2
  have hx : 65536 ≤ Real.exp 16 := by
    have hb : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hh := pow_le_pow_left₀ (by norm_num) hb 16
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have ht := tailExponent he hs
  have hb : Real.log (2*a/δ) + 16 ≤ (16:ℝ)^2 * (2*f:ℕ) * R * ε^2 / 2 := by linarith
  have hc := Real.exp_le_exp.mpr hb
  rw [Real.exp_add,Real.exp_log (by positivity)] at hc
  rw [neg_mul,neg_mul,neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hn := (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*(a:ℝ)/δ by positivity)).trans hc
  have hf := mul_le_mul_of_nonneg_left hn hd.le
  rw [← mul_assoc,mul_div_cancel₀ _ hd.ne'] at hf
  linarith only [hf]

end TrimmedKeyl487
