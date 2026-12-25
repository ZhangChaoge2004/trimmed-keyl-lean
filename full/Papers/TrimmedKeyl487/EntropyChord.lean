import Papers.TrimmedKeyl487.EntropyMidpoint

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

theorem midpointChord (F : ℝ → ℝ) {C : ℝ} (hu : ∀ s ∈ Icc (0:ℝ) 1, F s ≤ C)
    (h0 : F 0 = 0) (h1 : 0 ≤ F 1)
    (hm : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 2 * F ((x+y)/2) ≤ F x + F y)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    F s ≤ s * F 1 := by
  let D := fun t : ℝ => F t - t * F 1
  let A := D '' Icc (0:ℝ) 1
  have hA : BddAbove A := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (sub_le_self _ (mul_nonneg ht.1 h1)).trans (hu _ ht)
  have hle (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : F x - x * F 1 ≤ sSup A :=
    le_csSup hA (mem_image_of_mem D hx)
  have hbound : sSup A ≤ sSup A / 2 := by
    refine csSup_le ⟨D s,mem_image_of_mem D hs⟩ ?_
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    dsimp only [D]
    rcases le_total t (1/2) with ht2|ht2
    · have h := hm 0 (2*t) le_rfl (by linarith) (by linarith)
      rw [show (0+2*t)/2 = t by ring,h0] at h
      linarith [hle (2*t) ⟨by linarith,by linarith⟩]
    · have h := hm (2*t-1) 1 (by linarith) (by linarith) le_rfl
      rw [show (2*t-1+1)/2 = t by ring] at h
      linarith [hle (2*t-1) ⟨by linarith,by linarith⟩]
  linarith [hle _ hs]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} {B : ℝ}

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem entropyCurveZero (hm : (∫ x, h x ∂μ) = 1) : entropyCurve μ h 0 1 = 0 := by
  simp [entropyCurve,weightEntropy,gaussShift,hm,entropyIntegrand]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem entropyCurveOne (μ : Measure E) [IsProbabilityMeasure μ] (h : E → ℝ) :
    entropyCurve μ h 1 0 = weightEntropy μ h := by
  simp [entropyCurve,gaussShiftZero]

theorem entropyChord (hμ : stableBlend μ) (hh : BoundedWeight h B) (hm : (∫ x, h x ∂μ) = 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    entropyCurve μ h s (1-s) ≤ s * weightEntropy μ h := by
  let F := fun t => entropyCurve μ h t (1-t)
  have hu (t) (_ : t ∈ Icc (0:ℝ) 1) : F t ≤ B^2 :=
    weightEntropyUpper (scaledWeight (gaussShiftWeight hh μ (1-t)) t) μ
  have h0 : F 0 = 0 := by simpa [F] using entropyCurveZero hm
  have h1 : F 1 = weightEntropy μ h := by simp [F,entropyCurveOne]
  have ht : 0 ≤ F 1 := h1.symm ▸ weightEntropyNonneg hh hm
  have h := midpointChord F hu h0 ht (fun _ _ hx hxy hy => entropyMidpoint hμ hh hx hxy hy) hs
  rw [h1] at h
  exact h

end
end TrimmedKeyl487
