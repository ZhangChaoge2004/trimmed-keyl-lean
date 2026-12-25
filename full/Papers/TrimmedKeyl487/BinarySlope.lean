import Papers.TrimmedKeyl487.BinaryGap

open Set
namespace TrimmedKeyl487
noncomputable section
variable {p q x : ℝ}

def binarySlope (p x : ℝ) : ℝ := (x-p)*(1-2*x)^2 / (x*(1-x))

theorem binaryGapDeriv (p : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (binaryGap p) (binarySlope p x) x := by
  have h := hasDerivAt_id' x
  have hl := ((h.log hx.ne').const_sub (Real.log p)).const_mul p
  have hr := ((((h.const_sub 1).log (sub_pos.mpr hx').ne').const_sub
    (Real.log (1-p))).const_mul (1-p))
  have ht := (((h.const_sub p).pow 2).const_mul 2)
  convert (hl.add hr).sub ht using 1
  · rfl
  unfold binarySlope
  have hh := sub_pos.mpr hx'
  norm_num
  field_simp
  ring

theorem binarySlopeNonpos (hx : 0 < x) (hxp : x < p) (hp : p ≤ 1) :
    binarySlope p x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxp.le) (sq_nonneg _))
    (mul_nonneg hx.le (sub_nonneg.mpr (hxp.le.trans hp)))

end
end TrimmedKeyl487
