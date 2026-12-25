import Papers.TrimmedKeyl487.EntropyChord

open MeasureTheory Set ProbabilityTheory QIT
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {B α : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ}

def ouWeight (μ : Measure E) (α : ℝ) (h : E → ℝ) (x : E) :=
  ∫ z, h (α • x + Real.sqrt (1-α^2) • z) ∂μ

theorem ouBounded (hh : BoundedWeight h B) (μ : Measure E) [IsProbabilityMeasure μ] (α : ℝ) :
    BoundedWeight (ouWeight μ α h) B :=
  weightComp (gaussShiftWeight hh μ (1-α^2)) (measurable_id.const_smul α)

theorem ouContraction (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂μ) = 1) (ha : 0 ≤ α) (hu : α ≤ 1) :
    weightEntropy μ (ouWeight μ α h) ≤ α^2 * weightEntropy μ h ∧
      α^2 * weightEntropy μ h ≤ α^2 * Real.log (∫ x, h x ^ 2 ∂μ) := by
  have hc := entropyChord hμ hh hm (s := α^2) ⟨sq_nonneg _,by nlinarith⟩
  rw [entropyCurve,Real.sqrt_sq ha] at hc
  exact ⟨hc,mul_le_mul_of_nonneg_left (weightEntropyLeLogSecond hh hm) (sq_nonneg α)⟩

end

theorem standardOU {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    weightEntropy (stdGaussian E) (ouWeight (stdGaussian E) (Real.exp (-t)) h) ≤
        Real.exp (-2*t) * weightEntropy (stdGaussian E) h ∧
    Real.exp (-2*t) * weightEntropy (stdGaussian E) h ≤
        Real.exp (-2*t) * Real.log (∫ x, h x ^ 2 ∂stdGaussian E) := by
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  rw [he]
  exact ouContraction (fun a b h => mixStandard a b h) hh hm (Real.exp_pos _).le hu

theorem gueOU (m : ℕ) {h : CMatrix (Fin m) → ℝ}
    (hh : BoundedWeight h B) (hm : (∫ X, h X ∂gueLaw m) = 1) (ha : 0 ≤ α) (hu : α ≤ 1) :
    weightEntropy (gueLaw m) (ouWeight (gueLaw m) α h) ≤
        α^2 * weightEntropy (gueLaw m) h ∧
    α^2 * weightEntropy (gueLaw m) h ≤ α^2 * Real.log (∫ X, h X ^ 2 ∂gueLaw m) := by
    have hb : BorelSpace (CMatrix (Fin m)) := inferInstance
    have ht : SecondCountableTopology (CMatrix (Fin m)) :=
      (Module.finBasis ℝ (CMatrix (Fin m))).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.secondCountableTopology
    exact @ouContraction B α (CMatrix (Fin m)) _ _ _ hb ht _ _ _ (gueMixLaw m) hh hm ha hu

end
end TrimmedKeyl487
