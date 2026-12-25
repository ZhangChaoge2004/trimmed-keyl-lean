import Papers.TrimmedKeyl487.OUPositive
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t s : ℝ}

def ouCross (t : ℝ) (x z : E) :=
  Real.sqrt (1-Real.exp (-2*t)) • x + (-Real.exp (-t)) • z

def ouVelocity (t : ℝ) (x z : E) := (-ouRatio t) • ouCross t x z

def ouWindow (t : ℝ) := {s : ℝ | 0 < s ∧ ‖ouRatio s‖ < ‖ouRatio t‖ + 1}

theorem ouWindowMem (ht : 0 < t) : ouWindow t ∈ 𝓝 t := by
  have hc : ContinuousAt ouRatio t :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (ouNoisePos ht).ne'
  exact inter_mem (lt_mem_nhds ht) (hc.norm (gt_mem_nhds (by linarith)))

theorem ouNoiseDiff (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => Real.sqrt (1-Real.exp (-2*r)))
      (Real.exp (-2*t)/Real.sqrt (1-Real.exp (-2*t))) t := by
  have he := ((((hasDerivAt_id' t).const_mul (-2)).exp).const_sub (1:ℝ)).sqrt
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -2*t < 0))).ne'
  convert he using 1
  ring

theorem ouVelocityDiff (ht : 0 < t) (x z : E) :
    HasDerivAt (fun r => ouPoint r x z) (ouVelocity t x z) t := by
  have ha : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have he := (ha.smul_const x).add ((ouNoiseDiff ht).smul_const z)
  have ha2 : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  have hb := (ouNoisePos ht).ne'
  have hv : ouVelocity t x z = (-Real.exp (-t)) • x +
      (Real.exp (-2*t)/Real.sqrt (1-Real.exp (-2*t))) • z := by
    rw [ouVelocity,ouCross,smul_add,smul_smul,smul_smul,ouRatio,neg_mul,div_mul_cancel₀ _ hb,
      neg_mul_neg,div_mul_eq_mul_div,← sq,← ha2]
  rw [hv]
  exact he

theorem ouCrossBound (ht : 0 < t) (x z : E) : ‖ouCross t x z‖ ≤ ‖x‖ + ‖z‖ := by
  have ha : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb : Real.sqrt (1-Real.exp (-2*t)) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,by linarith [Real.exp_pos (-2*t)]⟩
  unfold ouCross
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem ouVelocityBound (hs : s ∈ ouWindow t) (x z : E) :
    ‖ouVelocity s x z‖ ≤ (‖ouRatio t‖+1)*(‖x‖+‖z‖) := by
  rw [ouVelocity,norm_smul,norm_neg]
  exact mul_le_mul hs.2.le (ouCrossBound hs.1 x z) (norm_nonneg _) (by positivity)

end
end TrimmedKeyl487
