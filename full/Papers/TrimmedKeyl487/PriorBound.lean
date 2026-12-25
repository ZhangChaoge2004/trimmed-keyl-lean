import Papers.TrimmedKeyl487.PinskerDecision

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set Ω}

theorem priorBound {n d : ℕ} (hS : MeasurableSet S)
    (hk : klDiv μ ν ≤ ENNReal.ofReal (2*(n:ℝ)^2/d)) :
    equalPriorSuccess μ ν S ≤ 1/2 + (n:ℝ)/(2*Real.sqrt d) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have ht : (klDiv μ ν).toReal/2 ≤ (n:ℝ)^2/d := by
    rw [mul_div_assoc] at hb
    linarith
  have hx := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_div (sq_nonneg (n:ℝ)),Real.sqrt_sq (Nat.cast_nonneg n)] at hx
  apply (pinskerDecision hS hf).trans
  rw [show (n:ℝ)/(2*Real.sqrt d) = ((n:ℝ)/Real.sqrt d)/2 by ring]
  linarith

end
end TrimmedKeyl487
