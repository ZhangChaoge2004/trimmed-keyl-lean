import Papers.TrimmedKeyl487.OUDirichlet

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t s κ : ℝ}

theorem ouEntropyDissipation (hh : PositiveC1 h B c D) (ht : 0 < t) :
    HasDerivAt (fun u => weightEntropy (stdGaussian E) (timeOU u h))
      (-fisher (timeOU t h)) t := by
  have hu := evolvedPositiveC1 hh ht
  have hd := ouTimePair hh ht
  rw [ouDirichlet hh (entropySteinTest hu) ht] at hd
  simp_rw [entropySlopePair hu] at hd
  exact hd

theorem regularDissipation (hh : BoundedWeight h B) (hs : 0 < s) (hk : 0 < κ) (ht : 0 < t) :
    let g := ouRegular h (s,κ)
    HasDerivAt (fun u => weightEntropy (stdGaussian E) (timeOU u g))
      (-(∫ x, ‖gradient (timeOU t g) x‖^2 / timeOU t g x ∂stdGaussian E)) t := by
  have hd := ouEntropyDissipation (regularPositiveC1 hh hs hk) ht
  rw [fisherGradient] at hd
  exact hd

end
end TrimmedKeyl487
