import Papers.TrimmedKeyl487.DrawMean

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem drawIntegral (n : ℕ) (hj : Jᴴ * J = 1) (T : Set (Rotation d)) :
    (∫⁻ W, ∫⁻ U in T, ENNReal.ofReal (drawDensity n J W U) ∂rotations d ∂rotations b) =
      ∫⁻ U in T, ENNReal.ofReal (planeDensity n b (J * Jᴴ) U) ∂rotations d := by
  rw [lintegral_lintegral_swap (f := fun W U => ENNReal.ofReal (drawDensity n J W U))
    ((drawDensityMeas n J).ennreal_ofReal.aemeasurable)]
  simp_rw [drawMeanENN n hj]

end
end TrimmedKeyl487
