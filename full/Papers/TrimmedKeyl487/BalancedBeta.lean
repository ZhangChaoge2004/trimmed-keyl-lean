import Papers.TrimmedKeyl487.ShareBeta

open MeasureTheory ProbabilityTheory QIT Matrix Set
namespace TrimmedKeyl487
noncomputable section
variable {s : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem balancedBeta (hs : 0 < s) (hp : isPlane s P) :
    (rotations (2*s)).map (flagShare P) = betaMeasure s s :=
  shareBeta hp hs hs (by omega)

theorem balancedInterior (hs : 0 < s) (hp : isPlane s P) :
    ∀ᵐ U ∂rotations (2*s), flagShare P U ∈ Ioo (0:ℝ) 1 := by
  have h := betaInterior s s
  rw [← balancedBeta hs hp] at h
  exact ae_of_ae_map (shareContinuous _).measurable.aemeasurable h

end
end TrimmedKeyl487
