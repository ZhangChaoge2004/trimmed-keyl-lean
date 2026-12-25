import Papers.TrimmedKeyl487.MajorityCost

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {b : ℕ} {δ : ℝ}

theorem majorityTail (μ : Measure Y) [IsProbabilityMeasure μ] {G : Set Y}
    (hg : MeasurableSet G) (hd : 0 < δ) (hu : δ ≤ 1/3) (hp : 1-δ ≤ μ.real G)
    {B : Set (Fin b → Y)} (hb : MeasurableSet B)
    (hB : ∀ x ∈ B, 2*(goodRuns G x).card ≤ b) :
    (Measure.pi (fun _ => μ)).real B ≤ (Real.sqrt (4*δ*(1-δ)))^b := by
  let t := Real.sqrt ((1-δ)/δ)
  have ht : 1 ≤ t := (oddsMean hd hu).1
  have ht0 : 0 < t := by linarith
  have hn (y : Y) : 0 ≤ trialFactor G t y := by
    unfold trialFactor
    split <;> positivity
  obtain ⟨hi,hm⟩ := trialFactorMean μ hg ht hp
  have hi' : Integrable (fun x : Fin b → Y => ∏ i, trialFactor G t (x i))
      (Measure.pi fun _ => μ) := Integrable.fintype_prod
    (f := fun _ => trialFactor G t) (fun _ => hi)
  have hle := integral_mono ((integrable_const (1:ℝ)).indicator hb) hi'
    (show B.indicator (fun _ => (1:ℝ)) ≤ (fun x : Fin b → Y => ∏ i, trialFactor G t (x i)) from by
      intro x
      by_cases h : x ∈ B
      · rw [indicator_of_mem h]
        exact trialFactorLarge x ht (hB x h)
      · rw [indicator_of_notMem h]
        exact Finset.prod_nonneg fun _ _ => hn _)
  rw [integral_indicator hb,setIntegral_const,smul_eq_mul,mul_one,
    integral_fintype_prod_eq_pow,Fintype.card_fin] at hle
  exact hle.trans (pow_le_pow_left₀ (integral_nonneg fun y => hn y)
    (hm.trans_eq (oddsMean hd hu).2) b)

theorem majority401 (μ : Measure Y) [IsProbabilityMeasure μ] {G : Set Y}
    (hg : MeasurableSet G) (hd : 0 < δ) (hu : δ ≤ 1/3) (hp : 1-δ ≤ μ.real G)
    {B : Set (Fin 401 → Y)} (hb : MeasurableSet B)
    (hB : ∀ x ∈ B, 201 ≤ 401 - (goodRuns G x).card) :
    (Measure.pi (fun _ => μ)).real B ≤ (1/65536)*δ := by
  have hh := majorityTail μ hg hd hu hp hb fun x hx => by have := hB x hx; omega
  obtain ⟨he,h1,h2⟩ := boostConstants hd hu
  exact (hh.trans_eq he).trans (h1.trans h2)

end
end TrimmedKeyl487
