import Papers.TrimmedKeyl487.OrthogonalPair

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {v w : PureVector I} {ε : ℝ}

def pairedInput (h : v.overlap w = 0) (a b : ℝ) (ht : a^2+b^2 = 1) : PureVector I where
  amp := pairAmp v w a b
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace,dotProduct]
    simp_rw [mul_comm (pairAmp v w a b _)]
    rw [pairDot h,← sq,← sq,ht,Complex.ofReal_one]

theorem pairedOverlap (h : v.overlap w = 0) (a b c d : ℝ) (ht : a^2+b^2 = 1)
    (hs : c^2+d^2 = 1) :
    (pairedInput h a b ht).overlapSq (pairedInput h c d hs) = (a*c+b*d)^2 := by
  simp only [PureVector.overlapSq,PureVector.overlap,pairedInput,pairDot h,Complex.normSq_ofReal,sq]

theorem pairedFidelity (h : v.overlap w = 0) (a b : ℝ) (ht : a^2+b^2 = 1) :
    (pairedInput h a b ht).state.squaredFidelity v.state = a^2 := by
  have he : pairedInput h 1 0 (by norm_num) = v := by
    cases v
    simp only [pairedInput,PureVector.mk.injEq]
    funext i
    simp [pairAmp]
  rw [State.squaredFidelity_pure_right_eq_trace,PureVector.state_matrix,PureVector.state_matrix,
    PureVector.rankOneMatrix_mul_trace_re_eq_overlapSq]
  simpa only [he,mul_one,mul_zero,add_zero] using
    pairedOverlap h a b 1 0 ht (by norm_num)

end
end TrimmedKeyl487
