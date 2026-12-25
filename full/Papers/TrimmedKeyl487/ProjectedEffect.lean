import Papers.TrimmedKeyl487.EffectLength

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem rankOneProjected (v : PureVector I) {P : CMatrix I} (hs : Pᴴ = P) (hi : P * P = P) :
    rankOneMatrix (P *ᵥ v.amp) ≤ P := by
  have hv : rankOneMatrix v.amp ≤ 1 := by
    simpa only [v.trace_rankOne_eq_one,Complex.one_re,Complex.ofReal_one,one_smul] using
      QIT.State.posSemidef_le_trace_re_smul_one (rankOneMatrix_pos v.amp)
  have h := (Matrix.le_iff.mp hv).mul_mul_conjTranspose_same P
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hs,hi] at h
  rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,hs,Matrix.le_iff]
  exact h

theorem projectedLength (v : PureVector I) {P E : CMatrix I} (he : E.PosSemidef)
    (hs : Pᴴ = P) (hi : P * P = P) :
    effectLength E (P *ᵥ v.amp) ^ 2 ≤ (E * P).trace.re := by
  rw [effectLengthSq he,trace_mul_comm]
  exact cMatrix_trace_mul_le_of_le_posSemidef_left he (rankOneProjected v hs hi)

end
end TrimmedKeyl487
