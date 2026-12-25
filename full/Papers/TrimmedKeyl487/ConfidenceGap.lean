import Papers.TrimmedKeyl487.GuessProtocol
import Papers.TrimmedKeyl487.ProtocolWitness

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487
noncomputable section

theorem guessCostGap {c ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hu : δ < 1)
    (hc : 0 < c) (hg : ε^2 < c*Real.log 2) :
    1 < c * rate 1 1 (Real.log (2/δ)) ε := by
  have hL : Real.log 2 ≤ Real.log (2/δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have h0 : 0 < Real.log (2/δ) := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hL
  have h1 : 1 < c * (Real.log (2/δ)/ε^2) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < ε^2),one_mul]
    exact hg.trans_le (mul_le_mul_of_nonneg_left hL hc.le)
  unfold rate
  exact h1.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (le_min (by positivity) (by positivity))) hc.le)

theorem guessParameters {c cε : ℝ} (hc : 0 < c) (hε : 0 < cε) :
    ∃ m : ℕ, 1024 ≤ m ∧ 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ min cε (1/1024) ∧
      1/3 < 1-1/(m:ℝ) ∧ 1-1/(m:ℝ) < 1 ∧ (1/(m:ℝ))^2 < c*Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1024 (max (1/cε) (1/(c*Real.log 2))))
  obtain ⟨hm1,hm'⟩ := max_lt_iff.mp hm
  obtain ⟨hm2,hm3⟩ := max_lt_iff.mp hm'
  have hp : 0 < (m:ℝ) := by linarith
  have he : 0 < 1/(m:ℝ) := by positivity
  have hl : 1/(m:ℝ) ≤ 1/1024 := one_div_le_one_div_of_le (by norm_num) hm1.le
  have hu : 1/(m:ℝ) < cε := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hm2)
  have hv : 1/(m:ℝ) < c*Real.log 2 :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm3)
  refine ⟨m,by exact_mod_cast hm1.le,he,le_min hu.le hl,by linarith,by linarith,?_⟩
  nlinarith

theorem allConfidenceCounterexample {c cM cε : ℝ} (hc : 0 < c)
    (hM : 0 < cM) (hε : 0 < cε) :
    ∃ (d m : ℕ) (_ : NeZero d), 2 ≤ d ∧ 1024 ≤ m ∧
      Real.log 2 ≤ cM*d ∧ 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ min cε (1/1024) ∧
      1/3 < 1-1/(m:ℝ) ∧ 1-1/(m:ℝ) < 1 ∧
      fixedSuccess (trimmedPOVM d 1) 1 1 1 (1/m) (1-1/m) ∧
      1 < c * rate 1 1 (Real.log (2/(1-1/m))) (1/m) := by
  obtain ⟨m,hm,he,hs,hl,hu,hg⟩ := guessParameters hc hε
  obtain ⟨d,hd⟩ := exists_nat_gt (max 2 (Real.log 2 / cM))
  obtain ⟨hd1,hd2⟩ := max_lt_iff.mp hd
  have hd' : 2 ≤ d := by exact_mod_cast hd1.le
  let : NeZero d := ⟨by omega⟩
  refine ⟨d,m,inferInstance,hd',hm,?_,he,hs,hl,hu,guessProtocol _ (by omega),
    guessCostGap he (by linarith) hu hc hg⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hM).mp hd2).le

theorem sevenDimensionGap {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 1024 ≤ m ∧ Real.log 2 ≤ (1/9:ℝ)*7 ∧
      0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1/1024 ∧ 1/3 < 1-1/(m:ℝ) ∧ 1-1/(m:ℝ) < 1 ∧
      fixedSuccess (trimmedPOVM 7 1) 1 1 1 (1/m) (1-1/m) ∧
      1 < c * rate 1 1 (Real.log (2/(1-1/m))) (1/m) := by
  obtain ⟨m,hm,he,hs,hl,hu,hg⟩ := guessParameters hc (by norm_num : 0 < (1:ℝ)/1024)
  exact ⟨m,hm,by linarith [Real.log_two_lt_d9],he,le_trans hs (min_le_right _ _),hl,hu,
    guessProtocol _ (by omega),guessCostGap he (by linarith) hu hc hg⟩

theorem noAllConfidenceLower :
    ¬ ∃ c cM cε : ℝ, 0 < c ∧ 0 < cM ∧ 0 < cε ∧
    ∀ (d r M N : ℕ) (F ε δ : ℝ), 2 ≤ d → 1 ≤ r → r ≤ d → 1 ≤ M → 1 ≤ F → F ≤ d →
      0 < ε → ε ≤ cε → 0 < δ → δ < 1 →
      Real.log (2*M) ≤ cM*d*min (r:ℝ) F →
      ∀ (Y : Type) [MeasurableSpace Y] (E : GeneralPOVM Y (Word d N)),
        fixedSuccess E r M F ε δ →
        c * rate r F (Real.log (2*M/δ)) ε ≤ N := by
  rintro ⟨c,cM,cε,hc,hM,hε,h⟩
  obtain ⟨d,m,hi,hd,_,hl,he,hs,hδ,hu,hp,hg⟩ := allConfidenceCounterexample hc hM hε
  have hd' : 1 ≤ d := by omega
  have he' := hs.trans (min_le_left _ _)
  have hL : Real.log (2*(↑(1:ℕ):ℝ)) ≤ cM*d*min (↑(1:ℕ):ℝ) 1 := by simpa using hl
  have hb := h d 1 1 1 1 _ _ hd le_rfl hd' le_rfl le_rfl (by exact_mod_cast hd')
    he he' (by linarith) hu hL _ (trimmedPOVM d 1) hp
  exact hg.not_ge (by simpa only [Nat.cast_one,mul_one] using hb)

end
end TrimmedKeyl487
