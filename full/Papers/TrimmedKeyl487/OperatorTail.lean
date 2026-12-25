import Papers.TrimmedKeyl487.QuarterNet
import Papers.TrimmedKeyl487.RayControl
import Mathlib.Analysis.Complex.ExponentialBounds

open QIT MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {m : ℕ}

theorem gueOpTail (hm : 0 < m) :
    (gueLaw m).real {A | 16 < ‖A‖} ≤ 2 * 9^(2*m) * Real.exp (-32*m) := by
  obtain ⟨s,hs,hn,hc⟩ := quarterNet m
  let F := fun x : EuclideanSpace ℂ (Fin m) => {A : CMatrix (Fin m) | 8 ≤ |rayValue A x|}
  have h : {A | 16 < ‖A‖} ≤ᵐ[gueLaw m] ⋃ x ∈ s, F x := by
    filter_upwards [gueHermitianAE m] with A ha hA
    change 16 < ‖A‖ at hA
    by_contra h'
    have hu : ∀ y ∈ s, |rayValue A y| ≤ 8 := by
      intro y hy
      by_contra! hy'
      exact h' (mem_iUnion₂.mpr ⟨y,hy,hy'.le⟩)
    exact (not_le.mpr hA) ((rayControls ha (by norm_num) hn hc hu).trans (by norm_num))
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)).trans ?_
  refine (measureReal_biUnion_finset_le s F).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, 2 * Real.exp (-32*m) := Finset.sum_le_sum (fun x hx => rayTail hm (hn x hx))
    _ = 2 * s.card * Real.exp (-32*m) := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      have h' : (s.card:ℝ) ≤ 9^(2*m) := by exact_mod_cast hs
      gcongr

theorem netLoss (hm : 0 < m) :
    2 * 9^(2*m) * Real.exp (-32*m) < 1/256 := by
  have h1 : (512:ℝ) * 9^2 < Real.exp 32 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 32
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h2 : (512:ℝ) * 9^(2*m) < Real.exp (32*m) := by
    rw [mul_comm 32,Real.exp_nat_mul,pow_mul]
    have h3 : (512:ℝ) ≤ 512^m := le_self_pow₀ (by norm_num) hm.ne'
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_lt ?_
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h1 (by norm_num) hm.ne'
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem gueOpLoss (hm : 0 < m) : (gueLaw m).real {A | 16 < ‖A‖} < 1/256 :=
  (gueOpTail hm).trans_lt (netLoss hm)

end
end TrimmedKeyl487
