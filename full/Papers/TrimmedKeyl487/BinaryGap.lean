import Papers.TrimmedKeyl487.BinaryCost
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
namespace TrimmedKeyl487
noncomputable section
variable {p q x : ℝ}

def binaryGap (p x : ℝ) : ℝ :=
  p * (Real.log p - Real.log x) + (1-p) * (Real.log (1-p) - Real.log (1-x)) - 2*(p-x)^2

theorem binaryGapSelf (p : ℝ) : binaryGap p p = 0 := by simp [binaryGap]

theorem binaryGapEq (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q < 1) :
    binaryGap p q = binaryKL p q - 2*(p-q)^2 := by
  rw [binaryGap,binaryKL,Real.log_div hp.ne' hq.ne']
  rcases hp'.eq_or_lt with rfl|h
  · simp
  · rw [Real.log_div (sub_pos.mpr h).ne' (sub_pos.mpr hq').ne']

theorem binaryGapContinuous (hq : 0 < q) (hp : p ≤ 1) :
    ContinuousOn (binaryGap p) (Icc q p) := by
  have hl : ContinuousOn (fun x : ℝ => Real.log x) (Icc q p) :=
    continuousOn_id.log fun _ hx => (hq.trans_le hx.1).ne'
  have hr : ContinuousOn (fun x : ℝ => (1-p) * (Real.log (1-p) - Real.log (1-x))) (Icc q p) := by
    rcases hp.eq_or_lt with rfl|h
    · simp only [sub_self,zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_const.sub
        ((continuousOn_const.sub continuousOn_id).log fun _ hx =>
          (sub_pos.mpr (hx.2.trans_lt h)).ne'))
  exact ((continuousOn_const.mul (continuousOn_const.sub hl)).add hr).sub
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _))

end
end TrimmedKeyl487
