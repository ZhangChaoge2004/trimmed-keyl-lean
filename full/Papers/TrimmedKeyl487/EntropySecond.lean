import Papers.TrimmedKeyl487.EntropyWeight

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

theorem entropyTangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x * Real.log x ≤ x * Real.log m + x^2/m - x := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
    rw [Real.log_div hx.ne' hm.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hx.le
    linarith only [hmul, (show x*(x/m-1)=x^2/m-x by ring)]

theorem entropyLeLogSecond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℝ) (hg : ∀ᵐ z ∂μ, 0 ≤ g z)
    (hI : Integrable g μ) (hI2 : Integrable (fun z => g z^2) μ)
    (hIH : Integrable (fun z => g z * Real.log (g z)) μ) (hmass : ∫ z, g z ∂μ = 1) :
    ∫ z, g z * Real.log (g z) ∂μ ≤ Real.log (∫ z, g z^2 ∂μ) := by
  let m := ∫ z, g z^2 ∂μ
  have hm1 : 1 ≤ m := by
    have hh := integral_mono_ae (hI.add hI) (hI2.add (integrable_const (1:ℝ)))
      (Filter.Eventually.of_forall fun z => show g z + g z ≤ g z^2 + 1 by nlinarith [sq_nonneg (g z-1)])
    simp only [Pi.add_apply, integral_add hI hI, integral_add hI2 (integrable_const (1:ℝ)),
      integral_const, probReal_univ, one_smul, hmass] at hh
    dsimp only [m]
    linarith
  have hm : 0 < m := by linarith
  have hbound : ∀ᵐ z ∂μ, g z * Real.log (g z) ≤ g z * Real.log m + g z^2/m - g z :=
    hg.mono (fun _ hz => entropyTangent hz hm)
  have hint := integral_mono_ae hIH (((hI.mul_const (Real.log m)).add (hI2.div_const m)).sub hI) hbound
  calc
    _ ≤ _ := hint
    _ = Real.log m := by
      change (∫ z, (g z * Real.log m + g z^2 / m) - g z ∂μ) = Real.log m
      rw [integral_sub (f := fun z => g z * Real.log m + g z^2 / m)
        ((hI.mul_const _).add (hI2.div_const _)) hI,
        integral_add (hI.mul_const _) (hI2.div_const _), integral_mul_const, integral_div,
        hmass]
      change 1 * Real.log m + m / m - 1 = Real.log m
      rw [div_self hm.ne']
      ring

theorem weightEntropyLeLogSecond {X : Type} [MeasurableSpace X] {B : ℝ} {h : X → ℝ}
    (hh : BoundedWeight h B) {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : (∫ x, h x ∂μ) = 1) :
    weightEntropy μ h ≤ Real.log (∫ x, h x ^ 2 ∂μ) :=
  entropyLeLogSecond μ h (Filter.Eventually.of_forall hh.lo) (weightIntegrable hh μ)
    (weightSqIntegrable hh μ) (weightEntropyIntegrable hh μ) hm

end
end TrimmedKeyl487
