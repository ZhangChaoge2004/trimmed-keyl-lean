import Papers.TrimmedKeyl487.ProtocolWitness

namespace TrimmedKeyl487

theorem logConvention {M : ℕ} {δ : ℝ} (hM : 1 ≤ M) (hd : 0 < δ) (hu : δ < 1) :
    let L := Real.log (2*M/δ)
    let l := max (Real.log (2*M)) (Real.log (1/δ))
    l ≤ L ∧ L ≤ 2*l := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have ha : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
  have hb : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hs : Real.log (2*M/δ) = Real.log (2*M) + Real.log (1/δ) := by
    rw [Real.log_div (by positivity) hd.ne',one_div,Real.log_inv,sub_eq_add_neg]
  dsimp only
  rw [hs]
  exact ⟨max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha),
    (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm⟩

end TrimmedKeyl487
