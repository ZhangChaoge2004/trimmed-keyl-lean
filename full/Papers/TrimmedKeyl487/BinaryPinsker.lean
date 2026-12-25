import Papers.TrimmedKeyl487.BinarySlope

open Set
namespace TrimmedKeyl487
noncomputable section
variable {p q x : ℝ}

theorem binaryGapAntitone (hq : 0 < q) (hp : p ≤ 1) :
    AntitoneOn (binaryGap p) (Icc q p) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=binarySlope p) (convex_Icc _ _)
    (binaryGapContinuous hq hp)
  · rw [interior_Icc]
    exact fun _ hx => (binaryGapDeriv p (hq.trans hx.1) (hx.2.trans_le hp)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ hx => binarySlopeNonpos (hq.trans hx.1) hx.2 hp

theorem binaryPinsker (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    2*(p-q)^2 ≤ binaryKL p q := by
  have h := binaryGapAntitone hq hp (left_mem_Icc.mpr hqp.le) (right_mem_Icc.mpr hqp.le) hqp.le
  rwa [binaryGapSelf,binaryGapEq (hq.trans hqp) hp hq (hqp.trans_le hp),sub_nonneg] at h

end
end TrimmedKeyl487
