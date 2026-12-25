import Papers.TrimmedKeyl487.DonationMean
import Papers.TrimmedKeyl487.FullEffect

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem keylPairing (σ : CMatrix (ModelIndex h)) {g : FlagUnitary d → ℝ} (hg : Continuous g) :
    (∫ U, g U * (σ * keylDensity h U).trace.re ∂TKBounds.flagHaar d) =
    (σ * keylMoment h g).trace.re := by
  let F := fun U => (g U : ℂ) • keylDensity h U
  have hc : Continuous F := (Complex.continuous_ofReal.comp hg).smul (keylContinuous h)
  have hi := hc.integrable_of_hasCompactSupport (μ:=TKBounds.flagHaar d)
    (HasCompactSupport.of_compactSpace _)
  have hm : (∫ U, F U ∂TKBounds.flagHaar d) = keylMoment h g := by
    ext i j
    exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm hi).symm
  let L : CMatrix (ModelIndex h) →ₗ[ℝ] ℝ :=
    { toFun := fun X => (σ * X).trace.re
      map_add' := by intro X Y; rw [Matrix.mul_add,trace_add,Complex.add_re]
      map_smul' := by
        intro r X
        rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
        rfl }
  rw [← hm,← show (∫ U, (σ * F U).trace.re ∂TKBounds.flagHaar d) =
      (σ * ∫ U, F U ∂TKBounds.flagHaar d).trace.re from
        L.toContinuousLinearMap.integral_comp_comm hi]
  simp only [F,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

end
end TrimmedKeyl487
