import Papers.TrimmedKeyl487.DrawDensity

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem drawMean (n : ℕ) (hj : Jᴴ * J = 1) (U : Rotation d) :
    (∫ W, drawDensity n J W U ∂rotations b) = planeDensity n b (J * Jᴴ) U := by
  unfold drawDensity planeDensity
  rw [integral_const_mul,planePower n hj,div_eq_mul_inv,mul_assoc]

theorem drawMeanENN (n : ℕ) (hj : Jᴴ * J = 1) (U : Rotation d) :
    (∫⁻ W, ENNReal.ofReal (drawDensity n J W U) ∂rotations b) =
      ENNReal.ofReal (planeDensity n b (J * Jᴴ) U) := by
  have hc : Continuous (fun W => drawDensity n J W U) :=
    drawDensityFixed n J U
  have hi := hc.integrable_of_hasCompactSupport (μ:=rotations b) (HasCompactSupport.of_compactSpace _)
  rw [← drawMean n hj]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun W =>
    drawDensityNonneg n hj W U)).symm

end
end TrimmedKeyl487
