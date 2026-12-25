import Papers.TrimmedKeyl487.EffectiveDimensions
import Papers.TrimmedKeyl487.TailSmall

namespace TrimmedKeyl487

theorem largeScale {F r L ε : ℝ} (hF : 1 ≤ F) (hl : Real.log 6 ≤ L)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hp : L / ε^2 ≤ F * min r F / 10^12) :
    1 ≤ L/ε^2 ∧ Real.sqrt (L / ((1/10^12)*ε^2)) ≤ F ∧
    10^8 < Real.sqrt (L / ((1/10^12)*ε^2)) := by
  have h1 : 1 ≤ L := (show 1 ≤ Real.log 6 from
    (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])).trans hl
  have h2 := mul_self_le_mul_self he.le hs
  have hF0 : 0 ≤ F := by linarith
  refine ⟨(le_div_iff₀ (sq_pos_of_pos he)).mpr (by nlinarith only [h1,h2]),?_,?_⟩
  · rw [Real.sqrt_le_iff]
    refine ⟨hF0,?_⟩
    rw [show L / ((1/10^12)*ε^2) = 10^12 * (L/ε^2) by field_simp]
    nlinarith only [hp,mul_le_mul_of_nonneg_left (min_le_right r F) hF0]
  · rw [Real.lt_sqrt (by norm_num : 0 ≤ (10:ℝ)^8)]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [h1,h2]

theorem ratioConstants {P F f r u : ℝ} (hr : 1 ≤ r) (hF : 1 ≤ F)
    (hf : F ≤ 4*f) (hp : 0 < P) (hu : 0 < u) (hc : u^3 = f*P)
    (hs : P ≤ F * min r F / 10^12) :
    u/f = (P/f^2)^(1/3:ℝ) ∧ u/f ≤ (16/10^12:ℝ)^(1/3:ℝ) ∧
    (16/10^12:ℝ)^(1/3:ℝ) < 1/2 ∧ (4/10^12:ℝ)⁻¹ ≤ f*r/P ∧
    (16/10^12:ℝ)^(-2/3:ℝ) ≤ f*u/P := by
  have hf0 : 0 < f := by linarith
  have hF0 : 0 < F := by linarith
  have hq : P/f^2 ≤ 16/10^12 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hs,mul_le_mul_of_nonneg_left (min_le_right r F) hF0.le,
      mul_self_le_mul_self hF0.le hf]
  have hr' : (4/10^12:ℝ)⁻¹ ≤ f*r/P := by
    apply (le_div_iff₀ hp).2
    nlinarith only [hs,mul_le_mul_of_nonneg_left (min_le_left r F) hF0.le,
      mul_le_mul_of_nonneg_right hf (show 0 ≤ r by linarith)]
  have root (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have eq : (u/f)^3 = P/f^2 := by rw [div_pow,hc]; field_simp
  have huq : u/f = (P/f^2)^(1/3:ℝ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [eq,root _ (by positivity)]
  refine ⟨huq,huq.trans_le (Real.rpow_le_rpow (by positivity) hq (by norm_num)),?_,hr',?_⟩
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [root _ (by positivity)]
    norm_num
  · have hh := Real.rpow_le_rpow_of_nonpos (show 0 < P/f^2 by positivity) hq
      (by norm_num : (-2/3:ℝ) ≤ 0)
    refine hh.trans_eq ?_
    rw [show (-2/3:ℝ) = -(1/3)*2 by norm_num,Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity),← huq,Real.rpow_two]
    field_simp
    nlinarith only [hc]

theorem cubeScale {f u L ε : ℝ} (hf : 2 ≤ f) (hl : Real.log 6 ≤ L)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hu : 0 < u) (hc : u^3 = f*(L/ε^2)) :
    100 < (2 * Real.log 6 * 1024^2)^(1/3:ℝ) ∧ (2 * Real.log 6 * 1024^2)^(1/3:ℝ) ≤ u := by
  have h1 : 1 ≤ Real.log 6 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])
  have h0 : 0 < Real.log 6 := by linarith
  have hL : 0 < L := by linarith
  have hx : ((2 * Real.log 6 * 1024^2)^(1/3:ℝ))^3 = 2 * Real.log 6 * 1024^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hx]
    linarith
  · apply (pow_le_pow_iff_left₀ (by positivity) hu.le (by decide : 3 ≠ 0)).mp
    rw [hx,hc,← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    have hz : 1024^2 * ε^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self he.le hs]
    nlinarith only [mul_le_mul_of_nonneg_left hz h0.le,hl,mul_le_mul_of_nonneg_right hf hL.le]

end TrimmedKeyl487
