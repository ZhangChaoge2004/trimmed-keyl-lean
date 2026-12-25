import Papers.TrimmedKeyl487.ScaledRegions
import Papers.TrimmedKeyl487.MatchedRate

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d r M : ℕ} [NeZero d] {F ε δ K X : ℝ}

theorem matchedRegion (hdim : 2 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d) (hM : 1 ≤ M)
    (hF : 1 ≤ F) (hFd : F ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ)
    (hu : δ ≤ 1/3) (hL : Real.log (2*M) ≤ (1/9:ℝ)*d*min (r:ℝ) F)
    (hk : 1 ≤ K) (hx : costRegion K r F (Real.log (2*M/δ)/ε^2) X) :
    (∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 257*((K+1)*X) ∧ fixedSuccess (trimmedPOVM d N) r M F ε δ) ∧
    (∀ (N : ℕ) (Y : Type) [MeasurableSpace Y] (E : GeneralPOVM Y (Word d N)),
      fixedSuccess E r M F ε δ → lowerConstant * X ≤ K*N) := by
  have h0 := (logSixBound hM hd hu).1.trans (logSixBound hM hd hu).2
  have hl := zero_lt_one.trans_le h0
  have hf := zero_lt_one.trans_le hF
  have hr' : 0 ≤ (r:ℝ) := by positivity
  have hb := scaledRegion hk hr' hf (by positivity) hx
  rw [← rateInPrecision hr' hf.le hl.le he] at hb
  obtain ⟨⟨N,hn,hm,hp⟩,ht⟩ := matchedRate hdim hr hrd hM hF hFd he hs hd hu hL
  refine ⟨⟨N,hn,hm.trans (mul_le_mul_of_nonneg_left hb.2 (by norm_num)),hp⟩,?_⟩
  intro n Y _ E ha
  have hc : 0 ≤ lowerConstant := by unfold lowerConstant; positivity
  apply (mul_le_mul_of_nonneg_left hb.1 hc).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht n Y E ha) (zero_le_one.trans hk)

end
end TrimmedKeyl487
