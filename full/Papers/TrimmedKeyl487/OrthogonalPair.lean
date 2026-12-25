import QIT.States.Purification.PureGeometry
import QIT.States.Geometry.PureTargetFidelity
import Mathlib.Tactic.Ring

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {v w : PureVector I} {ε : ℝ}

theorem selfPair (v : PureVector I) : ∑ i, star (v.amp i) * v.amp i = 1 := by
  simpa only [rankOneMatrix_trace,dotProduct,mul_comm] using v.trace_rankOne_eq_one

theorem reversePair (h : v.overlap w = 0) : w.overlap v = 0 := by
  simpa [PureVector.overlap,mul_comm] using congrArg star h

def pairAmp (v w : PureVector I) (a b : ℝ) := fun i =>
  (a:ℂ) * v.amp i + (b:ℂ) * w.amp i

theorem pairDot (h : v.overlap w = 0) (a b c d : ℝ) :
    ∑ i, star (pairAmp v w a b i) * pairAmp v w c d i = ((a*c+b*d:ℝ):ℂ) := by
  have hr := reversePair h
  unfold PureVector.overlap at h hr
  calc
    _ = ∑ i, (((a:ℂ)*c) * (star (v.amp i) * v.amp i) +
      ((a:ℂ)*d) * (star (v.amp i) * w.amp i) +
      ((b:ℂ)*c) * (star (w.amp i) * v.amp i) +
      ((b:ℂ)*d) * (star (w.amp i) * w.amp i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [pairAmp,star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,h,hr,selfPair,mul_one,
      mul_zero,add_zero,Complex.ofReal_add,Complex.ofReal_mul]

end
end TrimmedKeyl487
