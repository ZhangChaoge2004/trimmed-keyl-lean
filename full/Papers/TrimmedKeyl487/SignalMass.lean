import Papers.TrimmedKeyl487.SignalMoments

open QIT Matrix MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → ℝ}

theorem thresholdCS (hs : Measurable s) (hi : Integrable (fun x => s x ^ 2) μ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, s x ∂μ) ≤ a + Real.sqrt ((∫ x, s x ^ 2 ∂μ) * μ.real {x | a ≤ s x}) := by
  let E := {x | a ≤ s x}
  have he : MeasurableSet E := measurableSet_le measurable_const hs
  let g := E.indicator (1 : Ω → ℝ)
  have hg : Measurable g := measurable_one.indicator he
  have hge (x : Ω) : 0 ≤ g x := by
    simp only [g,Set.indicator,Pi.one_apply]
    split <;> norm_num
  have heq (x : Ω) : g x ^ 2 = g x := by
    simp only [g,Set.indicator,Pi.one_apply]
    split <;> norm_num
  have mg : MemLp g 2 μ := (memLp_const (1:ℝ)).indicator he
  have ms := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr hi
  have hp : Real.HolderConjugate 2 2 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun x => ‖s x‖) (g := g)
    hp (Filter.Eventually.of_forall (fun x => norm_nonneg (s x))) (Filter.Eventually.of_forall hge)
    (by simpa using ms.norm) (by simpa using mg)
  have hx (x : Ω) : ‖s x‖ ^ (2:ℝ) = s x ^ 2 := by norm_num [Real.norm_eq_abs,sq_abs]
  have hy (x : Ω) : g x ^ (2:ℝ) = g x := by simpa using heq x
  have he' : (∫ x, g x ∂μ) = μ.real E := integral_indicator_one he
  simp only [hx,hy,he',← Real.sqrt_eq_rpow] at hc
  rw [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg (s x))]
  have hi' : Integrable (fun x => ‖s x‖ * g x) μ := ms.norm.integrable_mul mg
  have hl (x : Ω) : s x ≤ a + ‖s x‖ * g x := by
    by_cases h : x ∈ E
    · simp only [g,indicator_of_mem h,Pi.one_apply,mul_one,Real.norm_eq_abs]
      exact (le_abs_self _).trans (le_add_of_nonneg_left ha)
    · have h' : ¬ a ≤ s x := h
      simpa only [g,indicator_of_notMem h,mul_zero,add_zero] using (lt_of_not_ge h').le
  have hu := integral_mono (ms.integrable (by norm_num)) ((integrable_const a).fun_add hi') hl
  rw [integral_add (integrable_const a) hi',integral_const,probReal_univ,one_smul] at hu
  exact hu.trans (add_le_add_right hc _)

theorem thresholdMass (hs : Measurable s) (hi : Integrable (fun x => s x ^ 2) μ)
    (h1 : 1/2 ≤ ∫ x, s x ∂μ) (h2 : (∫ x, s x ^ 2 ∂μ) ≤ 2) :
    1/32 ≤ μ.real {x | 1/4 ≤ s x} := by
  have hl := h1.trans (thresholdCS hs hi (1/4) (by norm_num))
  have hu := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h2
    (measureReal_nonneg (μ := μ) (s := {x | 1/4 ≤ s x})))
  have hn : (0:ℝ) ≤ 2 * μ.real {x | 1/4 ≤ s x} := by positivity
  nlinarith [Real.sq_sqrt hn]

variable {f r : ℕ}

theorem signalMass (k : r ≤ f) (hr : 0 < r) :
    letI : NeZero f := ⟨by omega⟩
    letI : NeZero (2*f) := ⟨by omega⟩
    let t : f < 2*f := by omega
    1/32 ≤ (signalLaw (2*f) f).real {p | 1/4 ≤ signal k t p} := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  have t : f < 2*f := by omega
  exact thresholdMass (signalMeasurable k t) (signalSqIntegrable k t hr)
    (signalMeanLower k t hr) (signalSecondUpper k t hr)

end
end TrimmedKeyl487
