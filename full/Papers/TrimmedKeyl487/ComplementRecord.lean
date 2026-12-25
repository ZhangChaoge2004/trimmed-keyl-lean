import Papers.TrimmedKeyl487.PlaneProbability

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {P : CMatrix (Fin d)} {J : Matrix (Fin d) (Fin b) ℂ}

theorem complementDensity (n b : ℕ) (P : CMatrix (Fin d)) (U : Rotation d) :
    planeDensity n b (1-P) U =
      ((sectorDim (rowLabel d n) d : ℝ)/sectorDim (rowLabel d n) b) * (1-flagShare P U)^n := by
  rw [planeDensity,shareComplement]

theorem complementLaw (n b : ℕ) (P : CMatrix (Fin d)) :
    planeFlagLaw n b (1-P) = (rotations d).withDensity (fun U =>
      ENNReal.ofReal (((sectorDim (rowLabel d n) d : ℝ)/sectorDim (rowLabel d n) b) *
        (1-flagShare P U)^n)) := by
  simp_rw [planeFlagLaw,complementDensity]

omit [NeZero b] [NeZero d] in
theorem balancedComplement (hp : isPlane b P) (hd : d = 2*b) : isPlane b (1-P) := by
  have h := projectionComplement hp
  rwa [show d-b=b by omega] at h

end
end TrimmedKeyl487
