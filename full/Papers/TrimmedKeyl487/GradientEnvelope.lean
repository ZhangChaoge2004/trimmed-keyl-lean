import Papers.TrimmedKeyl487.LastDonation
import Papers.TrimmedKeyl487.Output

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def gradientEnvelope (A : CMatrix (Fin d)) (U : FlagUnitary d) :=
  TKBounds.sectorRead h (A*A) U + (rowCount h:ℝ) * (A*A).trace.re

theorem gradientEnvelopeSum (A : CMatrix (Fin d)) (U : FlagUnitary d) :
    gradientEnvelope h A U = ∑ i, (donationReal h i + (rowCount h:ℝ)) *
      (TKBounds.flagConjugate (A*A) U i i).re := by
  have he : ∑ i, (TKBounds.flagConjugate (A*A) U i i).re = (A*A).trace.re := by
    rw [← Complex.re_sum]
    change (star U.val * (A*A) * U.val).trace.re = _
    have hu := (Unitary.mem_iff.mp U.property).2
    rw [trace_mul_cycle,hu,Matrix.one_mul]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,he,gradientEnvelope]
  simp [TKBounds.sectorRead,TKBounds.weightedFlagRead,donationReal,Complex.mul_re]

theorem gradientEnvelopeNonneg [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    (hb : ‖A‖ ≤ 1) (U : FlagUnitary d) : 0 ≤ gradientEnvelope h A U := by
  obtain ⟨hx,hy,_⟩ := TKBounds.sectorDirectionalBounds h A ha.eq hb U
  have hg : 0 ≤ 2 * gradientEnvelope h A U := hx.trans hy
  linarith

end
end TrimmedKeyl487
