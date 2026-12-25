import Papers.TrimmedKeyl487.MatchedRate

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d M : ℕ} {F ε δ : ℝ}

theorem rateAboveHalf (r : ℕ) (hm : 1 ≤ M) (hf : 0 ≤ F)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hl : δ < 1) :
    (1:ℝ)/2 < rate r F (Real.log (2*M/δ)) ε := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hlog : (1:ℝ)/2 < Real.log (2*M/δ) := by
    have h1 : (2:ℝ) < 2*M/δ := (lt_div_iff₀ hd).mpr (by linarith)
    exact lt_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 < Real.log 2)
      (Real.log_lt_log (by norm_num) h1)
  have hp : 0 < Real.log (2*M/δ) := by linarith
  unfold rate
  apply lt_add_of_lt_of_nonneg _ (le_min (by positivity) (by positivity))
  rw [lt_div_iff₀ (by positivity : 0 < ε^2)]
  nlinarith

theorem upperAllConfidence [NeZero d] (r : ℕ) (hm : 1 ≤ M) (hf : 0 ≤ F)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hl : δ < 1) :
    let T := rate r F (Real.log (2*M/δ)) ε
    ∃ N : ℕ, 1 ≤ N ∧ 256*T ≤ N ∧ (N:ℝ) < 258*T ∧
      fixedSuccess (trimmedPOVM d N) r M F ε δ := by
  obtain ⟨N,hn,hb,hc,hs⟩ := upperRateInteger (d:=d) r hm hf he hu hd hl
  exact ⟨N,hn,hb,by linarith [rateAboveHalf r hm hf he hu hd hl],hs⟩

end
end TrimmedKeyl487
