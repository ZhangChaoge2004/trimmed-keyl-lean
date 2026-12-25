import Papers.TrimmedKeyl487.BinaryHit
import Papers.TrimmedKeyl487.BinaryTrial

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem hitProcessing {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω B) [IsMarkovKernel K] {S : Set (Ω × B)}
    (hS : MeasurableSet S) (hf : klDiv P Q ≠ ∞) {a : ℕ} {δ p : ℝ}
    (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) (hp : 1/128 ≤ p)
    (hl : p ≤ (P ⊗ₘ K).real S) (hq : (Q ⊗ₘ K).real S ≤ δ/(32768*a)) :
    let q₀ := δ/(32768*a)
    binaryKL p q₀ ≤ (klDiv P Q).toReal ∧
    p * Real.log (p / (Real.exp 1 * q₀)) ≤ binaryKL p q₀ ∧
    Real.log (2*a/δ)/128 ≤ p * Real.log (p / (Real.exp 1 * q₀)) := by
  obtain ⟨h0,h1,_⟩ := nullRateBounds ha hd hu
  have h2 := h1.trans (by norm_num : (1:ℝ)/128 < 1)
  have hp0 : 0 < p := h0.trans (h1.trans_le hp)
  obtain ⟨hpos,hdata⟩ := binaryOfFiniteTrial P Q K hS hf (hp0.trans_le hl) (hq.trans_lt h2)
  exact ⟨(binaryHitMono h0 (h1.le.trans hp) hl measureReal_le_one).trans
    ((binaryRefMono measureReal_le_one hpos hq h2 ((h1.le.trans hp).trans hl)).trans hdata),
    binarySimpleLower hp0 (hl.trans measureReal_le_one) h0 h2, binarySimpleCost ha hd hu hp⟩

end
end TrimmedKeyl487
