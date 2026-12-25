import Papers.TrimmedKeyl487.FrobeniusRate

open QIT MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {d N : ℕ} {F ε : ℝ}

theorem frobeniusCost (M : GeneralPOVM Y (Word d N)) (hd : 9 ≤ d)
    (hf : 1 ≤ F) (hfd : F ≤ d) (he : 0 < ε) (he' : ε ≤ 1/1024)
    (hm : fixedSuccess M 1 1 F ε (1/3)) :
    lowerConstant * Real.sqrt F ≤ N := by
  have hd' : (9:ℝ) ≤ d := by exact_mod_cast hd
  have hl : Real.log (2*(1:ℕ)) ≤ (1/9:ℝ)*d*min ((1:ℕ):ℝ) F := by
    rw [Nat.cast_one,min_eq_left hf,mul_one,mul_one]
    linarith [Real.log_two_lt_d9]
  have h := lowerExplicit M (by omega) (a:=1) (r:=1) le_rfl le_rfl hf hfd he he'
    (by norm_num) le_rfl hl hm
  have hl' := logSixBound (a:=1) le_rfl (δ:=1/3) (by norm_num) le_rfl
  norm_num only [Nat.cast_one] at h hl'
  exact (mul_le_mul_of_nonneg_left
    (frobeniusRate hf (hl'.1.trans hl'.2) he (by linarith))
    (by unfold lowerConstant; positivity)).trans h

end
end TrimmedKeyl487
