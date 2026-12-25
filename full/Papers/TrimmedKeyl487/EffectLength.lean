import QIT.Coding.Quantum.BlowingUp.Geometry
import QIT.Util.SDP.HermitianPSDTraceDuality
import QIT.Core.POVMProbability
import QIT.States.TraceNorm.Spectral

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def effectLength (E : CMatrix I) (x : I → ℂ) := ‖WithLp.toLp 2 (psdSqrt E *ᵥ x)‖

theorem effectLengthSq {E : CMatrix I} (he : E.PosSemidef) (x : I → ℂ) :
    effectLength E x ^ 2 = (rankOneMatrix x * E).trace.re := by
  rw [effectLength,← rankOneMatrix_trace_re_eq_norm_sq,
    rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
    (psdSqrt_isHermitian E).eq,trace_mul_comm,← Matrix.mul_assoc,
    psdSqrt_mul_self_of_posSemidef he,trace_mul_comm]

theorem effectSplit (E P : CMatrix I) (x : I → ℂ) :
    effectLength E x ≤ effectLength E (P *ᵥ x) + effectLength E ((1-P) *ᵥ x) := by
  have hh : psdSqrt E *ᵥ x =
      psdSqrt E *ᵥ (P *ᵥ x) + psdSqrt E *ᵥ ((1-P) *ᵥ x) := by
    rw [← mulVec_add,← add_mulVec,add_sub_cancel,one_mulVec]
  unfold effectLength
  rw [hh,WithLp.toLp_add]
  exact norm_add_le _ _

theorem effectLengthBound {H : ℕ} (E : POVM (Fin H) I) (i : Fin H) (x : I → ℂ) :
    effectLength (E.effects i) x ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
  have he : E.effects i ≤ 1 := by
    rw [← E.sum_eq_one]
    exact Finset.single_le_sum (fun j _ => (E.pos j).nonneg) (Finset.mem_univ i)
  rw [effectLengthSq (E.pos i),← rankOneMatrix_trace_re_eq_norm_sq]
  simpa only [Matrix.mul_one] using
    cMatrix_trace_mul_le_of_le_posSemidef_left (rankOneMatrix_pos x) he

end
end TrimmedKeyl487
