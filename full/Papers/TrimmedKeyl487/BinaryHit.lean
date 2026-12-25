import Papers.TrimmedKeyl487.BinaryCost

namespace TrimmedKeyl487
noncomputable section

theorem binaryHitMono {p v q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hpv : p ≤ v)
    (hv : v ≤ 1) : binaryKL p q ≤ binaryKL v q := by
  have hp := hpv.trans hv
  rcases hp.eq_or_lt with h | h
  · rw [le_antisymm hpv (hv.trans h.ge)]
  have hp0 := hq.trans_le hqp
  have hv0 := hp0.trans_le hpv
  have hq1 := hqp.trans_lt h
  have h1 := ratioLogShift hv0.le hp0 hq
  have h2 := ratioLogShift (sub_nonneg.mpr hv) (sub_pos.mpr h) (sub_pos.mpr hq1)
  have h3 := xlogRatioLower hv0.le hp0
  have h4 := xlogRatioLower (sub_nonneg.mpr hv) (sub_pos.mpr h)
  have h5 := Real.log_nonneg ((one_le_div hq).mpr hqp)
  have h6 := Real.log_nonpos (div_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq1.le))
    ((div_le_one (sub_pos.mpr hq1)).mpr (sub_le_sub_left hqp 1))
  have hx := mul_nonneg (sub_nonneg.mpr hpv) (sub_nonneg.mpr (h6.trans h5))
  unfold binaryKL
  linarith only [h1,h2,h3,h4,hx]

end
end TrimmedKeyl487
