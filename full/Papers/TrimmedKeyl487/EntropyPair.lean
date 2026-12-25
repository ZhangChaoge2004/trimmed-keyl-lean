import Papers.TrimmedKeyl487.EntropyTest
import Papers.TrimmedKeyl487.EntropySecond

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {X : Type} [MeasurableSpace X] {B : ℝ} {H : X × X → ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem prodMeanMass (hH : BoundedWeight H B) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ p, H p ∂μ.prod μ) = ∫ x, prodMean μ H x ∂μ :=
  integral_prod H (weightIntegrable hH _)

theorem prodMeanTest (hH : BoundedWeight H B) {g : X → ℝ} (hg : Integrable g μ) :
    (∫ p, H p * g p.1 ∂μ.prod μ) = ∫ x, prodMean μ H x * g x ∂μ := by
  rw [integral_prod _ (weightMulIntegrable hH (hg.comp_fst μ))]
  simp only [prodMean,integral_mul_const]

theorem prodMeanTestSwap (hH : BoundedWeight H B) (hs : ∀ p, H p.swap = H p)
    {g : X → ℝ} (hg : Integrable g μ) :
    (∫ p, H p * g p.2 ∂μ.prod μ) = ∫ x, prodMean μ H x * g x ∂μ := by
  rw [← integral_prod_swap (fun p => H p * g p.2)]
  simp only [hs,Prod.snd_swap]
  exact prodMeanTest hH hg

theorem entropyPairIntegrated (hH : BoundedWeight H B) (hs : ∀ p, H p.swap = H p)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hi : Integrable a μ)
    (hl : Integrable (fun x => Real.log (a x)) μ) {c : ℝ} (hc : 0 < c) :
    2 * (∫ x, prodMean μ H x * Real.log (a x) ∂μ) - (∫ x, prodMean μ H x ∂μ) * Real.log c ≤
    weightEntropy (μ.prod μ) H - (∫ x, prodMean μ H x ∂μ) + (∫ x, a x ∂μ)^2 / c := by
  have hf : Integrable (fun p => H p * Real.log (a p.1)) (μ.prod μ) :=
    weightMulIntegrable hH (hl.comp_fst μ)
  have hg : Integrable (fun p => H p * Real.log (a p.2)) (μ.prod μ) :=
    weightMulIntegrable hH (hl.comp_snd μ)
  have h0 := weightIntegrable hH (μ.prod μ)
  have hk := h0.mul_const (Real.log c)
  have he := weightEntropyIntegrable hH (μ.prod μ)
  have hp := (hi.mul_prod hi).div_const c
  have hle := integral_mono ((hf.add hg).sub hk) ((he.sub h0).add hp)
    (fun p => entropyPairTest (hH.lo p) (ha p.1) (ha p.2) hc)
  simp only [Pi.add_apply,Pi.sub_apply] at hle
  rw [integral_sub (f := fun p => H p * Real.log (a p.1) + H p * Real.log (a p.2))
      (hf.add hg) hk,integral_add hf hg,integral_mul_const,
    integral_add (f := fun p => entropyIntegrand (H p) - H p) (he.sub h0) hp,
    integral_sub he h0,integral_div,integral_prod_mul,prodMeanMass hH,
    prodMeanTest hH hl,prodMeanTestSwap hH hs hl] at hle
  simpa only [weightEntropy,two_mul,sq] using hle

theorem entropySymmetricPair (hH : BoundedWeight H B) (hs : ∀ p, H p.swap = H p)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    2 * weightEntropy μ (prodMean μ H) ≤ weightEntropy (μ.prod μ) H +
      entropyIntegrand (∫ x, prodMean μ H x ∂μ) := by
  let r := prodMean μ H
  let m := ∫ x, r x ∂μ
  have hr := weightProdMean hH μ
  have hm : 0 ≤ m := integral_nonneg hr.lo
  suffices ∀ δ : ℝ, 0 < δ → 2 * weightEntropy μ r ≤ weightEntropy (μ.prod μ) H +
      entropyIntegrand m + 2*δ by
    change 2 * weightEntropy μ r ≤ weightEntropy (μ.prod μ) H + entropyIntegrand m
    by_contra! hu
    have h := this ((2 * weightEntropy μ r - (weightEntropy (μ.prod μ) H +
      entropyIntegrand m))/4) (by linarith)
    linarith
  intro δ hd
  have hi : Integrable (fun x => r x + δ) μ := (weightIntegrable hr μ).add (integrable_const δ)
  have hc : 0 < m + δ := by positivity
  have ht := entropyPairIntegrated hH hs (fun x => add_pos_of_nonneg_of_pos (hr.lo x) hd)
    hi (weightLogIntegrable hr μ hd) hc
  have he : (∫ x, r x + δ ∂μ) = m+δ := by
    rw [integral_add (weightIntegrable hr μ) (integrable_const δ),integral_const,
      probReal_univ,one_smul]
  have hsq : (m+δ)^2 / (m+δ) = m+δ := by field_simp
  change 2 * (∫ x, r x * Real.log (r x + δ) ∂μ) - m * Real.log (m+δ) ≤
    weightEntropy (μ.prod μ) H - m + (∫ x, r x + δ ∂μ)^2 / (m+δ) at ht
  rw [he,hsq] at ht
  have hlow : weightEntropy μ r ≤ ∫ x, r x * Real.log (r x + δ) ∂μ :=
    entropyLeShifted hr μ hd
  linarith [(entropyShift hm hd).2]

end
end TrimmedKeyl487
