import Papers.TrimmedKeyl487.Majority
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {δ : ℝ}

theorem oddsMean (hd : 0 < δ) (hu : δ ≤ 1/3) :
    let t := Real.sqrt ((1-δ)/δ)
    1 ≤ t ∧ (1-δ)*t⁻¹ + δ*t = Real.sqrt (4*δ*(1-δ)) := by
  have h0 : 0 < 1-δ := by linarith
  let t := Real.sqrt ((1-δ)/δ)
  have h1 : 1 ≤ t := by
    unfold t
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact (le_div_iff₀ hd).2 (by linarith)
  have ht : 0 < t := by linarith
  have ht' : t^2 = (1-δ)/δ := Real.sq_sqrt (by positivity)
  have he : (1-δ)*t⁻¹ = δ*t := by
    rw [← div_eq_mul_inv,div_eq_iff ht.ne']
    linarith only [(eq_div_iff hd.ne').mp ht']
  refine ⟨h1,?_⟩
  change (1-δ)*t⁻¹ + δ*t = _
  rw [he]
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [congrArg (fun x : ℝ => δ*x) ((eq_div_iff hd.ne').mp ht')]

theorem boostConstants (hd : 0 < δ) (hu : δ ≤ 1/3) :
    (Real.sqrt (4*δ*(1-δ)))^401 = (4*δ*(1-δ))^(401/2:ℝ) ∧
    (4*δ*(1-δ))^(401/2:ℝ) ≤ 4*δ*(8/9:ℝ)^(399/2:ℝ) ∧
    4*δ*(8/9:ℝ)^(399/2:ℝ) ≤ (1/65536)*δ := by
  have h0 : 0 < 1-δ := by linarith
  have h1 : 4*δ*(1-δ) ≤ 8/9 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · rw [show (401/2:ℝ) = 1 + 399/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
    exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
      (by positivity) (by positivity)
  · have h2 : (8/9:ℝ)^(399/2:ℝ) ≤ 1/262144 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp
      rw [← Real.rpow_mul_natCast (by positivity),show (399/2:ℝ)*(↑(2:ℕ):ℝ) = ↑(399:ℕ) by norm_num,
        Real.rpow_natCast]
      have hx : (8/9:ℝ)^10 ≤ 1/2 := by norm_num
      calc
        _ ≤ (8/9:ℝ)^(10*36) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
        _ ≤ (1/2:ℝ)^36 := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hx 36
        _ = _ := by norm_num
    linarith only [mul_le_mul_of_nonneg_left h2 hd.le]

end
end TrimmedKeyl487
