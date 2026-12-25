import Papers.TrimmedKeyl487.KnownObservableCost
import Papers.TrimmedKeyl487.BatchComparison
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TrimmedKeyl487
noncomputable section

theorem batchLowLogExample :
    let L := Real.log (2*(↑(1:ℕ):ℝ)/(9/10))
    let P := L/(1/2)^2
    0 < L ∧ L < 1 ∧ Real.sqrt P ≤ 2 ∧ criticalRank 2 P ≤ 2 ∧
      batchScale 2 2 P L < P + geometry 2 2 P := by
  let x : ℝ := 2*(↑(1:ℕ):ℝ)/(9/10)
  let P := Real.log x/(1/2)^2
  have hl := Real.log_pos (show 1 < x by norm_num [x])
  have hu : Real.log x < 1 := (Real.log_lt_log (by norm_num [x])
    (show x < Real.exp 1 by unfold x; norm_num; linarith [Real.exp_one_gt_d9])).trans_eq
      (Real.log_exp 1)
  have hp : 0 < P := by unfold P; positivity
  have hv : P ≤ 4 := by
    unfold P
    apply (div_le_iff₀ (by norm_num)).mpr
    exact hu.le.trans_eq (by norm_num)
  have h1 : Real.sqrt P ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h2 : criticalRank 2 P ≤ 2 := by
    have hk : 0 ≤ criticalRank 2 P := by unfold criticalRank; positivity
    apply (pow_le_pow_iff_left₀ hk (by norm_num : (0:ℝ) ≤ 2) (by decide : 3 ≠ 0)).mp
    rw [criticalCubed (by norm_num) hp.le]
    linarith
  exact ⟨hl,hu,h1,h2,batchLowLog (by norm_num) (by norm_num) hp hl hu h2⟩

end
end TrimmedKeyl487
