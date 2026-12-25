import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487
noncomputable section

/- 沿用原验证工程 Coherent487.Posterior 的实数相对熵估计。 -/
def binaryKL (p q : ℝ) : ℝ :=
  p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))

theorem xlogRatioLower {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) :
    v-w ≤ v*Real.log (v/w) := by
  rcases hv.eq_or_lt with hv | hv
  · subst v; simp; linarith
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hv hw)
    rw [inv_div] at h
    have h' := mul_le_mul_of_nonneg_left h hv.le
    rw [mul_sub, mul_one, (show v*(w/v)=w by field_simp)] at h'
    exact h'

/-- 正的参照概率下的二元判决。零概率由扩展实数相对熵单独处理。 -/
theorem plantedBinaryCost {M : ℕ} {p q δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/3) (hp : (1:ℝ)/128 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hqsmall : q ≤ δ/(32768*M)) :
    Real.log (2*M/δ) / 128 ≤ binaryKL p q := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ)<M := by linarith
  have hδq := (le_div_iff₀ (by positivity)).mp hqsmall
  have hq1 : q < 1 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hm)]
  have hqM : q*(8*M/δ) ≤ p := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hp hδ.le]
  have hr : 4*(2*(M:ℝ)/δ) ≤ p/q := by
    apply (le_div_iff₀ hq).mpr
    linarith only [hqM, (show 4*(2*(M:ℝ)/δ)*q = q*(8*M/δ) by ring)]
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hfour : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  norm_num at htwo
  have hL : 0 ≤ Real.log (2*M/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hp0 : 0 ≤ p := by linarith
  have hmain := mul_le_mul hp (show Real.log (2*M/δ) ≤ Real.log (p/q)-1 by linarith) hL hp0
  have hc := xlogRatioLower (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  unfold binaryKL
  linarith

theorem ratioLogShift {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hu : 0 < u) :
    p * Real.log (p/u) - p * Real.log (p/q) = p * Real.log (q/u) := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simp
  rw [Real.log_div hp.ne' hu.ne',Real.log_div hp.ne' hq.ne',Real.log_div hq.ne' hu.ne']
  ring

theorem binaryRefMono {p q u : ℝ} (hp : p ≤ 1) (hq : 0 < q) (hqu : q ≤ u) (hu : u < 1)
    (hup : u ≤ p) : binaryKL p u ≤ binaryKL p q := by
  have hu0 := hq.trans_le hqu
  have hp0 := hu0.trans_le hup
  have hq1 := hqu.trans_lt hu
  have hx := Real.log_le_sub_one_of_pos (div_pos hq hu0)
  have hy := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hu))
  have ht : p * (q/u - 1) + (1-p)*((1-q)/(1-u)-1) ≤ 0 := by
    apply le_of_mul_le_mul_right _ (mul_pos hu0 (sub_pos.mpr hu))
    rw [zero_mul]
    calc
      _ = (q-u)*(p-u) := by field_simp [(sub_pos.mpr hu).ne']; ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqu) (sub_nonneg.mpr hup)
  have ha := ratioLogShift hp0.le hq hu0
  have hb := ratioLogShift (sub_nonneg.mpr hp) (sub_pos.mpr hq1) (sub_pos.mpr hu)
  unfold binaryKL
  linarith only [ha,hb,ht,mul_le_mul_of_nonneg_left hx hp0.le,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp)]

theorem binarySimpleLower {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q < 1) :
    p * Real.log (p / (Real.exp 1 * q)) ≤ binaryKL p q := by
  have hc := xlogRatioLower (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  unfold binaryKL
  rw [Real.log_div hp.ne' (mul_pos (Real.exp_pos _) hq).ne',
    Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,Real.log_div hp.ne' hq.ne']
  linarith

end
end TrimmedKeyl487
