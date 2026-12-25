import Papers.TrimmedKeyl487.OUFisher

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B s κ t : ℝ}

theorem regularGradient (hh : BoundedWeight h B) (hs : 0 < s) (hk : 0 < κ)
    (ht : 0 ≤ t) (x : E) :
    let g := ouRegular h (s,κ)
    gradient (timeOU t g) x = Real.exp (-t) •
      (∫ z, gradient g (Real.exp (-t) • x + Real.sqrt (1-Real.exp (-2*t)) • z)
        ∂stdGaussian E) := by
  rcases ht.eq_or_lt with h0|_
  · simp [← h0,timeOUZero]
  exact timeOUGradient (regularPositiveC1 hh hs hk) t x

theorem regularFisher (hh : BoundedWeight h B) (hs : 0 < s) (hk : 0 < κ)
    (ht : 0 ≤ t) :
    let g := ouRegular h (s,κ)
    (∫ x, ‖gradient (timeOU t g) x‖^2 / timeOU t g x ∂stdGaussian E) ≤
      Real.exp (-2*t) * (∫ x, ‖gradient g x‖^2 / g x ∂stdGaussian E) := by
  simp only [← fisherGradient]
  exact fisherContraction (regularPositiveC1 hh hs hk) ht

theorem fisherShift (hh : BoundedWeight h B) (hs : 0 < s) (ht : 0 ≤ t)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x, c ≤ h x) :
    fisher (timeOU (t+s) h) ≤ Real.exp (-2*t)*fisher (timeOU s h) := by
  have hu : PositiveC1 (timeOU s h) B c (ouGradBound E s B) :=
    ⟨timeOUBounded hh s,hc,timeOUFloor hh hl s,(timeOUSmooth hh hs).of_le (by simp),
      timeOUDiffBound hh hs⟩
  rw [← timeOUAdd hh ht hs.le]
  exact fisherContraction hu ht

end
end TrimmedKeyl487
