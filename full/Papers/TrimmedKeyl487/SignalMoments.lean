import Papers.TrimmedKeyl487.SignalIntegral

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {f r : ℕ} [NeZero (2*f)] [NeZero f] (k : r ≤ f) (t : f < 2*f)

theorem signalMeanLower (hr : 0 < r) :
    1/2 ≤ ∫ p, signal k t p ∂signalLaw (2*f) f := by
  have hf := NeZero.pos f
  obtain ⟨hi,he⟩ := signalMarginal k t hr
  obtain ⟨ht,hz⟩ := gueTraceZero (2*f)
  have hl := ht.const_mul (1/2 : ℝ)
  have hg := crossTraceIntegrable (f := f)
  have ha := (hl.fun_add hg).div_const (f:ℝ)
  have hb := integral_mono_ae ha hi ((gueBlockGain t).mono fun _ h =>
    div_le_div_of_nonneg_right h (Nat.cast_nonneg f))
  rw [he]
  refine le_trans ?_ hb
  rw [integral_div,integral_add hl hg,integral_const_mul,hz,mul_zero,zero_add,
    le_div_iff₀ (by exact_mod_cast hf : 0 < (f:ℝ))]
  linarith [crossTraceLower hf]

theorem signalSecondUpper (hr : 0 < r) :
    (∫ p, signal k t p ^ 2 ∂signalLaw (2*f) f) ≤ 2 := by
  have hh := signalSquareBound k t hr
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne f))] at hh
  exact hh

end
end TrimmedKeyl487
