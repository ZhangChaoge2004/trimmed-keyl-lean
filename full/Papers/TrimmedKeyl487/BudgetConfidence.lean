import Papers.TrimmedKeyl487.BudgetGeometry

namespace TrimmedKeyl487
variable {N q r F L ε : ℝ}
variable {M : ℕ} {δ : ℝ}

theorem budgetConfidence (hM : 1 ≤ M) (hN : 0 < N) (hr : 0 ≤ r) (hF : 0 ≤ F)
    (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hk : q ≤ 12*Real.sqrt N)
    (hb : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ N) :
    let L := Real.log (2*M/δ)
    256*L ≤ N*ε ∧ 32*(Real.log 8)*L ≤ Real.log 8*N*ε/8 ∧ L < 32*(Real.log 8)*L ∧
    Real.exp (-Real.log 8*N*ε/8) ≤ Real.exp (-L) ∧ Real.exp (-L) = δ/(2*M) ∧
    δ/(2*M) ≤ δ/2 ∧ 2*L ≤ N^2*ε^2/(64*(N+q*F)) ∧
    2*M*Real.exp (-(N^2*ε^2)/(64*(N+q*F))) ≤ 2*M*Real.exp (-2*L) ∧
    2*M*Real.exp (-2*L) = δ^2/(2*M) ∧ δ^2/(2*M) ≤ δ/2 := by
  let L := Real.log (2*M/δ)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hl : 0 < L := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have h8 : 1 < Real.log 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (by linarith [Real.exp_one_lt_d9])
  obtain ⟨hp,_,_,hg⟩ := budgetGeometry hN hr hF hl he hqr hk hb
  have hne : 256*L ≤ N*ε := hp.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]) hN.le)
  have h1 : 32*(Real.log 8)*L ≤ Real.log 8*N*ε/8 := by
    linarith only [mul_le_mul_of_nonneg_left hne (show 0 ≤ Real.log 8 by linarith)]
  have h2 : L < 32*(Real.log 8)*L := by
    linarith only [mul_lt_mul_of_pos_right h8 hl,hl]
  have h3 : Real.exp (-Real.log 8*N*ε/8) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith only [h1,h2])
  have heq : Real.exp (-L) = δ/(2*M) := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  have hhalf : δ/(2*M) ≤ δ/2 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  have h4 : 2*L ≤ N^2*ε^2/(64*(N+q*F)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hg]
  refine ⟨hne,h1,h2,h3,heq,hhalf,h4,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith only [h4]
  · rw [show -2*L = -L + -L by ring,Real.exp_add,heq]
    field_simp
  · exact (div_le_div_of_nonneg_right (by nlinarith : δ^2 ≤ δ) (by positivity)).trans hhalf

end TrimmedKeyl487
