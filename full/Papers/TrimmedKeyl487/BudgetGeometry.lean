import Papers.TrimmedKeyl487.SaturatedConstant

namespace TrimmedKeyl487
variable {N q r F L ε : ℝ}

theorem saturatedBranchConstant (hn : 0 < N) (hr : 0 ≤ r) (hf : 0 ≤ F)
    (hl : 0 < L) (he : 0 < ε) (hq : q ≤ 12*Real.sqrt N)
    (hb : 256 * TKBounds.rate r F L ε ≤ N) (hs : (F*L/ε^2)^(1/3:ℝ) < r) :
    128*L*q*F ≤ 1536*Real.sqrt N*L*F ∧ 1536*Real.sqrt N*L*F ≤ N^2*ε^2/2 := by
  have hk := mul_le_mul_of_nonneg_right hq (show 0 ≤ L*F by positivity)
  have h := saturatedConstant hr hf hl he hb hs
  rw [threeHalvesSqrt hn] at h
  have hg := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg N)
  have hx : N * Real.sqrt N * ε^2 * Real.sqrt N = N^2 * ε^2 := by
    linear_combination N * ε^2 * Real.sq_sqrt hn.le
  rw [hx] at hg
  exact ⟨by linarith only [hk],by linarith only [hg,show 0 ≤ Real.sqrt N*L*F by positivity]⟩

theorem budgetGeometry (hn : 0 < N) (hr : 0 ≤ r) (hf : 0 ≤ F)
    (hl : 0 < L) (he : 0 < ε) (hqr : q ≤ r) (hq : q ≤ 12*Real.sqrt N)
    (hb : 256 * TKBounds.rate r F L ε ≤ N) :
    256 * L ≤ N * ε^2 ∧ 128*L*N ≤ N^2*ε^2/2 ∧ 128*L*q*F ≤ N^2*ε^2/2 ∧
      128*L*(N+q*F) ≤ N^2*ε^2 := by
  have hp := (TKBounds.copyBudget256 hn hr hf hl.le he hqr hq hb).1
  have hx : 128*L*N ≤ N^2*ε^2/2 := by linarith only [mul_le_mul_of_nonneg_right hp hn.le]
  have hg : 128*L*q*F ≤ N^2*ε^2/2 := by
    rcases le_or_gt r ((F*L/ε^2)^(1/3:ℝ)) with hs | hs
    · obtain ⟨_,h1,h2⟩ := rankBranchConstant hr hf hl he hqr hb hs
      exact h1.trans h2
    · obtain ⟨h1,h2⟩ := saturatedBranchConstant hn hr hf hl he hq hb hs
      exact h1.trans h2
  exact ⟨hp,hx,hg,by linarith only [hx,hg]⟩

end TrimmedKeyl487
