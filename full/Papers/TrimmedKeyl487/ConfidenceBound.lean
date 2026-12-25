import Papers.TrimmedKeyl487.BinaryConfidence
import Papers.TrimmedKeyl487.SwapQuery
import Papers.TrimmedKeyl487.ConfidenceCopies

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {d r a N : ℕ} {ε δ F : ℝ}

theorem confidenceGap (he : 0 < ε) (hs : ε ≤ 1/1024) :
    ε < 2 * Real.sqrt 2 * ε * Real.sqrt (1-4*ε^2) := by
  have hx : (1/2:ℝ) ≤ Real.sqrt (1-4*ε^2) := by
    apply (Real.le_sqrt (by norm_num)
      (by nlinarith [mul_self_le_mul_self he.le hs])).mpr
    nlinarith [mul_self_le_mul_self he.le hs]
  have ht : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 := mul_lt_mul_of_pos_right ht (show 0 < ε from he)
  nlinarith only [h2,mul_le_mul_of_nonneg_left hx (show 0 ≤ Real.sqrt 2*ε by positivity)]

theorem confidenceHelstrom (M : GeneralPOVM Y (Word d N))
    (hdim : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hm : fixedSuccess M r a F ε δ) :
    (1-Real.sqrt (1-(1-8*ε^2)^(2*N)))/2 ≤ δ := by
  let x := Real.sqrt (1-4*ε^2)
  let y := 2*ε
  have hxy : x^2+y^2 = 1 := by
    unfold x y
    rw [Real.sq_sqrt (by nlinarith [mul_self_le_mul_self he.le hs])]
    ring
  have hxy' : x^2+(-y)^2 = 1 := by rwa [neg_sq]
  have hg : ε < Real.sqrt 2 * x * y := by
    unfold x y
    linarith only [confidenceGap he hs]
  have hp : ε < ((twoVector x y hxy).state.matrix * swapQuery).trace.re := by
    rw [swapRead]; exact hg
  have hq : ((twoVector x (-y) hxy').state.matrix * swapQuery).trace.re < -ε := by
    rw [swapRead,mul_neg]
    exact neg_lt_neg hg
  have h1 := repeatedTest M hdim hr ha hm _ _ swapQuery swapHermitian swapNorm.2 swapQueryTrace
    (by rw [swapSquareTrace,Complex.one_re]; exact hF) hp hq
  rw [twoSquared,show 1-2*y^2 = 1-8*ε^2 by unfold y; ring,← pow_mul] at h1
  exact h1

theorem confidenceBound (M : GeneralPOVM Y (Word d N))
    (hdim : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ) :
    Real.log (1/(4*δ*(1-δ))) / (-2 * Real.log (1-8*ε^2)) ≤ N ∧
    Real.log (1/δ) / ε^2 ≤ 300*N :=
  confidenceCopies hd hu he hs (confidenceHelstrom M hdim hr ha hF he hs hm)

end
end TrimmedKeyl487
