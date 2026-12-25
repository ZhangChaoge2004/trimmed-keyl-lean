import Papers.TrimmedKeyl487.UniformSingular

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → ℝ}

theorem powerMemLp {p : ℝ} (hp : 0 < p) (hs : Measurable s) (hn : ∀ x, 0 ≤ s x)
    (hi : Integrable (fun x => s x ^ p) μ) : MemLp s (ENNReal.ofReal p) μ := by
  rw [← integrable_norm_rpow_iff hs.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top]
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg (hn _)] using hi

theorem singularHolder (hs : Measurable s) (hn : ∀ x, 0 ≤ s x)
    (hi : Integrable s μ) (h4 : Integrable (fun x => s x ^ 4) μ) :
    (∫ x, s x ^ 2 ∂μ)^3 ≤ (∫ x, s x ∂μ)^2 * (∫ x, s x ^ 4 ∂μ) := by
  let A := fun x => s x ^ (2/3 : ℝ)
  let B := fun x => s x ^ (4/3 : ℝ)
  have ha (x) : 0 ≤ A x := Real.rpow_nonneg (hn _) _
  have hb (x) : 0 ≤ B x := Real.rpow_nonneg (hn _) _
  have ea (x) : A x ^ (3/2 : ℝ) = s x := by
    unfold A
    rw [← Real.rpow_mul (hn _)]
    norm_num
  have eb (x) : B x ^ (3:ℝ) = s x ^ 4 := by
    unfold B
    rw [← Real.rpow_mul (hn _)]
    norm_num
  have ec (x) : A x * B x = s x ^ 2 := by
    unfold A B
    rw [← Real.rpow_add_of_nonneg (hn _) (by norm_num) (by norm_num)]
    norm_num
  have hp : Real.HolderConjugate (3/2) 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have ma : MemLp A (ENNReal.ofReal (3/2)) μ := by
    apply powerMemLp (s := A) (by norm_num) (hs.pow_const _) ha
    simpa only [ea] using hi
  have mb : MemLp B (ENNReal.ofReal 3) μ := by
    apply powerMemLp (s := B) (by norm_num) (hs.pow_const _) hb
    simpa only [eb] using h4
  have hk := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Filter.Eventually.of_forall ha) (Filter.Eventually.of_forall hb) ma mb
  simp only [ea,eb,ec] at hk
  have hc := pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg (s x)) hk 3
  have h1 := integral_nonneg (μ := μ) (f := s) hn
  have hf : 0 ≤ (∫ x, s x ^ 4 ∂μ) := integral_nonneg (fun x => pow_nonneg (hn x) 4)
  rw [mul_pow,← Real.rpow_mul_natCast h1,← Real.rpow_mul_natCast hf] at hc
  norm_num at hc
  exact hc

theorem singularHalf [IsProbabilityMeasure μ] (hs : Measurable s) (hn : ∀ x, 0 ≤ s x)
    (h2 : Integrable (fun x => s x ^ 2) μ) (h4 : Integrable (fun x => s x ^ 4) μ)
    (e2 : (∫ x, s x ^ 2 ∂μ) = 1/2) (e4 : (∫ x, s x ^ 4 ∂μ) = 1/2) :
    Integrable s μ ∧ 1/2 ≤ (∫ x, s x ∂μ) := by
  have hi := ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr h2).integrable
    (by norm_num)
  have hh := singularHolder hs hn hi h4
  rw [e2,e4] at hh
  exact ⟨hi,by nlinarith [integral_nonneg (μ := μ) (f := s) hn]⟩

end
end TrimmedKeyl487
