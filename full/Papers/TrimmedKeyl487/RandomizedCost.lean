import Papers.TrimmedKeyl487.BoolKL
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem binaryEntropyBound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    -(p*Real.log p + (1-p)*Real.log (1-p)) ≤ p*Real.log (Real.exp 1 / p) := by
  have hc := xlogRatioLower (sub_nonneg.mpr hp1) (show (0:ℝ) < 1 by norm_num)
  rw [div_one] at hc
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  linarith

theorem binaryRateRatio {p : ℝ} (hp : 1/128 ≤ p) :
    47 < p / (4 * Real.exp 1 * (1/65536)) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith [Real.exp_one_lt_d9]

theorem nullRateBounds {M : ℕ} {δ : ℝ} (hm : 1 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    let q₀ := δ/(32768*M)
    0 < q₀ ∧ q₀ < 1/128 ∧ q₀ = 4*(1/65536)*Real.exp (-Real.log (2*M/δ)) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : (0:ℝ) < M := by linarith
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

theorem binarySimpleCost {M : ℕ} {δ p : ℝ} (hm : 1 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hp : 1/128 ≤ p) : Real.log (2*M/δ) / 128 ≤
      p * Real.log (p / (Real.exp 1 * (δ/(32768*M)))) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : (0:ℝ) < M := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 2*(M:ℝ)/δ from (le_div_iff₀ hd).mpr (by linarith))
  have hr : 2*(M:ℝ)/δ ≤ p / (Real.exp 1 * (δ/(32768*M))) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hx := (lt_div_iff₀ (by positivity)).mp (binaryRateRatio hp)
    rw [show 2*(M:ℝ)/δ * (Real.exp 1 * (δ/(32768*M))) = 4*Real.exp 1*(1/65536)
      by field_simp; ring]
    linarith [Real.exp_pos 1]
  have ht := mul_le_mul hp (Real.log_le_log (by positivity) hr) hl (by linarith : 0 ≤ p)
  linarith only [ht]

theorem boolKLRef (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q₀ : ℝ} (hu : 0 < q₀) (hu1 : q₀ < 1) (hp : q₀ ≤ P.real {true})
    (hq : Q.real {true} ≤ q₀) :
    ENNReal.ofReal (binaryKL (P.real {true}) q₀) ≤ klDiv P Q := by
  rcases (measureReal_nonneg : 0 ≤ Q.real {true}).eq_or_lt with hz | hpos
  · rw [boolNull P Q (hu.trans_le hp) hz.symm]
    exact le_top
  by_cases hf : klDiv P Q = ∞
  · rw [hf]
    exact le_top
  apply ENNReal.ofReal_le_of_le_toReal
  rw [boolKLEq P Q hf hpos (hq.trans_lt hu1)]
  exact binaryRefMono measureReal_le_one hpos hq hu1 hp

variable {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] (K : Kernel Ω Bool) [IsMarkovKernel K]

theorem randomizedBinaryCost {M : ℕ} {δ : ℝ} (hm : 1 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hp : 1/128 ≤ (K ∘ₘ P).real {true}) (hq : (K ∘ₘ Q).real {true} ≤ δ/(32768*M)) :
    ENNReal.ofReal (Real.log (2*M/δ)/128) ≤ klDiv P Q := by
  obtain ⟨h₀,h₁,_⟩ := nullRateBounds hm hd hu
  have h₂ : δ / (32768 * (M:ℝ)) < 1 := h₁.trans (by norm_num)
  have he := boolKLRef (K ∘ₘ P) (K ∘ₘ Q) h₀ h₂ (h₁.le.trans hp) hq
  exact (ENNReal.ofReal_le_ofReal (plantedBinaryCost hm hd hu hp measureReal_le_one h₀ le_rfl)).trans
    (he.trans (klDiv_comp_right_le P Q K))

end
end TrimmedKeyl487
