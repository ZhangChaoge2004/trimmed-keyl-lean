import Papers.TrimmedKeyl487.EntropyWeight

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {x a b c δ : ℝ}

theorem entropyLogTest (hx : 0 ≤ x) (ha : 0 < a) :
    x * Real.log a ≤ entropyIntegrand x - x + a := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa [entropyIntegrand] using ha.le
  have hl := Real.log_le_sub_one_of_pos (div_pos ha h)
  rw [Real.log_div ha.ne' h.ne'] at hl
  have ht := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub x (a / x),mul_div_cancel₀ _ h.ne'] at ht
  unfold entropyIntegrand
  linarith

theorem entropyPairTest (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    x * Real.log a + x * Real.log b - x * Real.log c ≤
      entropyIntegrand x - x + a*b/c := by
  have ht := entropyLogTest hx (div_pos (mul_pos ha hb) hc)
  rw [Real.log_div (mul_pos ha hb).ne' hc.ne',Real.log_mul ha.ne' hb.ne',mul_sub,mul_add] at ht
  exact ht

theorem entropyShift (hx : 0 ≤ x) (hd : 0 < δ) :
    entropyIntegrand x ≤ x * Real.log (x+δ) ∧
    x * Real.log (x+δ) ≤ entropyIntegrand x + δ := by
  refine ⟨?_,by linarith [entropyLogTest hx (show 0 < x+δ by positivity)]⟩
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [entropyIntegrand]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hx

variable {X : Type} [MeasurableSpace X] {B : ℝ} {h : X → ℝ}

theorem weightMulIntegrable (hh : BoundedWeight h B) {μ : Measure X} {g : X → ℝ}
    (hg : Integrable g μ) : Integrable (fun x => h x * g x) μ :=
  hg.bdd_mul (c := B) hh.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hh.lo x)]
      exact hh.hi x)

theorem weightLogIntegrable (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ]
    (hd : 0 < δ) : Integrable (fun x => Real.log (h x + δ)) μ := by
  refine weightComposeIntegrable hh μ (g := fun x => Real.log (x+δ)) ?_ (by fun_prop)
  exact (continuous_id.add continuous_const).continuousOn.log fun x hx =>
    (add_pos_of_nonneg_of_pos hx.1 hd).ne'

theorem entropyLeShifted (hh : BoundedWeight h B) (μ : Measure X) [IsFiniteMeasure μ]
    (hd : 0 < δ) :
    weightEntropy μ h ≤ ∫ x, h x * Real.log (h x + δ) ∂μ :=
  integral_mono (weightEntropyIntegrable hh μ)
    (weightMulIntegrable hh (weightLogIntegrable hh μ hd))
    (fun x => (entropyShift (hh.lo x) hd).1)

end
end TrimmedKeyl487
