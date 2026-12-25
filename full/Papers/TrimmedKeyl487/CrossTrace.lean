import Papers.TrimmedKeyl487.SingularHolder

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ} [NeZero f]

theorem sampledFirst :
    Integrable sampledSingular (sampleLaw f) ∧ 1/2 ≤ (∫ p, sampledSingular p ∂sampleLaw f) :=
  singularHalf sampledSingularMeasurable sampledSingularNonneg sampledSecond.1 sampledFourth.1
    sampledSecond.2 sampledFourth.2

theorem sampledHolderRatio :
    (∫ p, sampledSingular p ^ 2 ∂sampleLaw f) ^ (3/2 : ℝ) /
      Real.sqrt (∫ p, sampledSingular p ^ 4 ∂sampleLaw f) = 1/2 := by
  rw [sampledSecond.2,sampledFourth.2,Real.sqrt_eq_rpow,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 1/2)]
  norm_num

theorem sampledTrace (X : CMatrix (Fin (2*f))) :
    (∫ i, sampledSingular (X,i) ∂uniformColumn f) = traceNorm (crossBlock X) / f := by
  rw [uniformColumnIntegral]
  simp only [sampledSingular,singularTrace]

theorem crossTraceIntegrable :
    Integrable (fun X => traceNorm (crossBlock X)) (gueLaw (2*f)) := by
  have hi : Integrable sampledSingular ((gueLaw (2*f)).prod (uniformColumn f)) :=
    sampledFirst.1
  have hx := hi.integral_prod_left.mul_const (f:ℝ)
  have hf : (f:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simpa only [sampledTrace,div_mul_cancel₀ _ hf] using hx

theorem sampledTraceMean :
    (∫ p, sampledSingular p ∂sampleLaw f) =
      (∫ X, traceNorm (crossBlock X) ∂gueLaw (2*f)) / f := by
  rw [sampleLaw,integral_prod _ (sampledFirst (f := f)).1]
  simp only [sampledTrace,integral_div]

omit [NeZero f] in
theorem crossTraceLower (hf : 0 < f) :
    (f:ℝ)/2 ≤ ∫ X, traceNorm (crossBlock X) ∂gueLaw (2*f) := by
  let : NeZero f := ⟨hf.ne'⟩
  have hh := (sampledFirst (f := f)).2
  rw [sampledTraceMean,le_div_iff₀ (by exact_mod_cast hf : 0 < (f:ℝ))] at hh
  linarith

end
end TrimmedKeyl487
