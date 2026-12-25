import Papers.TrimmedKeyl487.OUOffsetEntropy

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem boundedFisherTime (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    IntegrableOn (fun s => fisher (timeOU s h)) (Ioi 0) ∧
      (∫ s in Ioi 0, fisher (timeOU s h)) = weightEntropy (stdGaussian E) h := by
  let g (n : ℕ) (s : ℝ) := fisher (timeOU s (shiftDensity (ouOffset n) h))
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi (n) : Integrable (g n) μ := (shiftIntegral hh (ouOffsetPositive n) hm).1
  have hn (n) : 0 ≤ᵐ[μ] g n :=
    Eventually.of_forall fun s => fisherNonnegative
      (timeOUBounded (shiftDensityBounds hh (ouOffsetPositive n).le).1 s)
  have hmono : ∀ᵐ s ∂μ, Monotone (fun n => g n s) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => offsetFisherIncreasing hh hs
  have ht : ∀ᵐ s ∂μ, Tendsto (fun n => g n s) atTop (𝓝 (fisher (timeOU s h))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (boundedFisherSpace hh hm hs).2
  obtain ⟨hf,hl⟩ := increasingIntegralFinite hi hn hmono ht (offsetTimeBound hh hm)
  have he : Tendsto (fun n => ∫ s, g n s ∂μ) atTop (𝓝 (weightEntropy (stdGaussian E) h)) :=
    (offsetEntropyLimit hh).congr' (Eventually.of_forall
      fun n => (shiftIntegral hh (ouOffsetPositive n) hm).2.symm)
  exact ⟨hf,tendsto_nhds_unique hl he⟩

end
end TrimmedKeyl487
