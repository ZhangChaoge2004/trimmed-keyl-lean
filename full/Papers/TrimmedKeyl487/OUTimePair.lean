import Papers.TrimmedKeyl487.EntropyTimeDiff

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t : ℝ}

def ouTransport (t : ℝ) (h g : E → ℝ) (x : E) :=
  ∫ z, g x * fderiv ℝ h (ouPoint t x z) (ouCross t x z) ∂stdGaussian E

omit [BorelSpace E] in
theorem ouRateTransport (t : ℝ) (h : E → ℝ) (x : E) :
    ouEntropyRate h t x = -ouRatio t * ouTransport t h (entropySlope (timeOU t h)) x := by
  unfold ouEntropyRate timeSlope ouSpeed ouVelocity ouTransport
  simp only [map_smul,smul_eq_mul,integral_const_mul]
  ring

theorem ouTimePair (hh : PositiveC1 h B c D) (ht : 0 < t) :
    HasDerivAt (fun s => weightEntropy (stdGaussian E) (timeOU s h))
      (-ouRatio t * ∫ x, ouTransport t h (entropySlope (timeOU t h)) x ∂stdGaussian E) t := by
  have hd := (ouEntropyTimeDiff hh ht).2
  simp_rw [ouRateTransport,integral_const_mul] at hd
  exact hd

theorem regularEntropyTime (hh : BoundedWeight h B) {s κ : ℝ}
    (hs : 0 < s) (hk : 0 < κ) (ht : 0 < t) :
    let g := ouRegular h (s,κ)
    HasDerivAt (fun u => weightEntropy (stdGaussian E) (timeOU u g))
      (-ouRatio t * ∫ x, ouTransport t g (entropySlope (timeOU t g)) x ∂stdGaussian E) t :=
  ouTimePair (regularPositiveC1 hh hs hk) ht

end
end TrimmedKeyl487
