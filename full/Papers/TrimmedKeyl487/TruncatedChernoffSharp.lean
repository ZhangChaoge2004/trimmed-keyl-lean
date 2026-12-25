import Papers.TrimmedKeyl487.TruncatedMarkov

open MeasureTheory
namespace TrimmedKeyl487
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {good : Set Ω} {e : Ω → ℝ} {N V x : ℝ}

theorem truncatedChernoffSharp (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V)
    (hm : TKBounds.TruncMoment μ good e N x V) :
    μ.real {z | z ∈ good ∧ x < e z} ≤ Real.exp (-(3*N^2*x^2)/(32*(N+V))) := by
  obtain ⟨ht,h1,h2,h3⟩ := chernoffParameter hN hx hx1 hV
  refine (truncatedMarkov hN ht (h1.trans (h2.trans h3)) hm).trans (Real.exp_le_exp.mpr ?_)
  exact (chernoffExponent hV _ _ _).trans_eq (chernoffSubstitution hN hV x)

end TrimmedKeyl487
