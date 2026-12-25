import Papers.TrimmedKeyl487.ScaledPrecision
import Mathlib.Analysis.Complex.ExponentialBounds

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {M : ℕ} {F ε δ : ℝ}

theorem precisionHalf (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1) :
    1/2 < Real.log (2*M/δ)/ε^2 := by
  have hx : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    ((le_div_iff₀ hd).mpr (by linarith : 2*δ ≤ 2*(M:ℝ)))
  rw [lt_div_iff₀ (sq_pos_of_pos he)]
  nlinarith [Real.log_two_gt_d9]

theorem smallBudgetRate (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) (hf : 0 ≤ F) (hf' : F ≤ 1) (r : ℕ) :
    rate r F (Real.log (2*M/δ)) ε ≤ 3 * (Real.log (2*M/δ)/ε^2) := by
  let P := Real.log (2*M/δ)/ε^2
  have hh : 1/2 < P := precisionHalf hm he he' hd hd'
  have hp : 0 < P := by linarith
  have hu : F ≤ 2*Real.sqrt P := by
    have h1 : 1/2 ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
    linarith
  have hl : 0 < Real.log (2*M/δ) := (div_pos_iff_of_pos_right (sq_pos_of_pos he)).mp hp
  rw [rateInPrecision (by positivity) hf hl.le he]
  simpa only [show (2:ℝ)+1 = 3 from by norm_num] using
    (scaledPrecision (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 ≤ (r:ℝ)) hf hp (Or.inr hu)).2

theorem targetFRange (d : ℕ) [NeZero d] : 0 ≤ (1:ℝ)-1/d ∧ (1:ℝ)-1/d < 1 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne _))
  have hd' := zero_lt_one.trans_le hd
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by linarith)),sub_lt_self _ (by positivity)⟩

end
end TrimmedKeyl487
