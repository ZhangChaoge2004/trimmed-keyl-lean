import Papers.TrimmedKeyl487.MatchedRate
import Papers.TrimmedKeyl487.RegimeExample

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ} {C : ℝ}

theorem criticalTimesSaturated {P : ℝ} (hp : 0 ≤ P) :
    criticalRank 1 P * saturatedCost 1 P = P := by
  rw [← criticalSquared zero_le_one hp,mul_comm,← pow_succ,criticalCubed zero_le_one hp,one_mul]

theorem exampleRate (hm : 1024 ≤ m) :
    rate (↑(m^2:ℕ):ℝ) 1 (Real.log (2*(↑(1:ℕ):ℝ)/(1/3))) (1/m) =
      exampleP m + saturatedCost 1 (exampleP m) := by
  have he := (exampleParameters hm).2.1
  have hp : 0 < exampleP m :=
    (sq_pos_of_pos (by exact_mod_cast (show 0 < m by omega) : 0 < (m:ℝ))).trans_le
      (examplePrecision hm).1
  rw [show (2:ℝ)*(↑(1:ℕ):ℝ)/(1/3) = 6 by norm_num,
    rateInPrecision (by positivity) zero_le_one (Real.log_nonneg (by norm_num)) he]
  exact congrArg (exampleP m + ·)
    ((rankTransition (by positivity : 0 ≤ (↑(m^2:ℕ):ℝ)) zero_lt_one hp).2.1.mpr
      (exampleRankLarge hm).le)

theorem exampleGap (hc : 0 < C) :
    ∃ m : ℕ, 1024 ≤ m ∧ C * saturatedCost 1 (exampleP m) <
      lowerConstant * (exampleP m + saturatedCost 1 (exampleP m)) := by
  have hc0 : 0 < lowerConstant := by unfold lowerConstant; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1024 ((C/lowerConstant)^3))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hm
  have h3 : 1024 ≤ m := by exact_mod_cast h1.le
  have h4 := (examplePrecision h3).1
  have hp : 0 < exampleP m := by nlinarith
  have hs : 0 < saturatedCost 1 (exampleP m) := by unfold saturatedCost; positivity
  have hr : C/lowerConstant < criticalRank 1 (exampleP m) := by
    have hu : 0 ≤ criticalRank 1 (exampleP m) := by unfold criticalRank; positivity
    rw [← pow_lt_pow_iff_left₀ (by positivity : 0 ≤ C/lowerConstant) hu (by decide : 3 ≠ 0),
      criticalCubed zero_le_one hp.le,one_mul]
    exact h2.trans_le ((show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith).trans h4)
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc0).mp hr) hs
  rw [mul_comm (criticalRank _ _) lowerConstant,mul_assoc,criticalTimesSaturated hp.le] at hl
  exact ⟨m,h3,hl.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.le) hc0.le)⟩

end
end TrimmedKeyl487
