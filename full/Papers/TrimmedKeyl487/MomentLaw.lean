import Papers.TrimmedKeyl487.BoundedMoments

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → ℝ} {Y : Ξ → ℝ}

theorem boundedMomentLaw (hx : Measurable X) (hy : Measurable Y)
    (hb : ∀ᵐ x ∂μ, X x ∈ Icc (0:ℝ) 1) (hc : ∀ᵐ y ∂ν, Y y ∈ Icc (0:ℝ) 1)
    (he : ∀ n : ℕ, (∫ x, (X x)^n ∂μ) = ∫ y, (Y y)^n ∂ν) :
    μ.map X = ν.map Y := by
  apply Measure.ext_of_complexMGF_eq hx.aemeasurable hy.aemeasurable
  funext z
  have h := boundedMomentSeries hx hb z
  simp_rw [he] at h
  exact h.unique (boundedMomentSeries hy hc z)

end
end TrimmedKeyl487
