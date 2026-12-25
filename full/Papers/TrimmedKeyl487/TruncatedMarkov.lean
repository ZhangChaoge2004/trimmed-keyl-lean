import Papers.TrimmedKeyl487.ChernoffParameter

open MeasureTheory
namespace TrimmedKeyl487
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {good : Set Ω} {e : Ω → ℝ} {N V x t : ℝ}

theorem truncatedMarkov (hN : 0 < N) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hm : TKBounds.TruncMoment μ good e N x V) :
    μ.real {z | z ∈ good ∧ x < e z} ≤
      Real.exp (t*N*x/4 + (3*N/2+V)*t^2 - N*t*x) := by
  classical
  let Y := good.indicator (fun z => Real.exp (N*t*e z))
  obtain ⟨hi,hu⟩ := hm t ht.le ht1
  have hy : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ good <;> simp [Y,hz,(Real.exp_pos _).le]
  have hs : {z | z ∈ good ∧ x < e z} ⊆ {z | Real.exp (N*t*x) ≤ Y z} := by
    rintro z ⟨hz,hx⟩
    change Real.exp (N*t*x) ≤ good.indicator (fun w => Real.exp (N*t*e w)) z
    rw [Set.indicator_of_mem hz]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le (mul_pos hN ht).le)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg hy hi (Real.exp (N*t*x))).trans hu)

end TrimmedKeyl487
