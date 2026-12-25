import Papers.TrimmedKeyl487.QRRawPoint
import Papers.TrimmedKeyl487.FullEffect

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem qrJordanEntry (T : CMatrix (ModelIndex h)) {g : FlagUnitary d → ℂ}
    (hg : Continuous g) (i j : ModelIndex h) :
    (T * keylWeighted h g + keylWeighted h g * T) i j =
      ∫ U, g U * (T * keylDensity h U + keylDensity h U * T) i j ∂flagHaar d := by
  let F := fun U => g U • keylDensity h U
  have hc : Continuous F := hg.smul (keylContinuous h)
  have hi := hc.integrable_of_hasCompactSupport (μ:=flagHaar d)
    (HasCompactSupport.of_compactSpace _)
  have hm : (∫ U, F U ∂flagHaar d) = keylWeighted h g := by
    ext a b
    exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.integral_comp_comm hi).symm
  let L : CMatrix (ModelIndex h) →ₗ[ℂ] ℂ :=
    { toFun := fun X => (T * X + X * T) i j
      map_add' := by
        intro X Y
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
        ring
      map_smul' := by
        intro c X
        rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,Matrix.smul_apply]
        rfl }
  rw [← hm]
  refine Eq.trans (L.toContinuousLinearMap.integral_comp_comm hi).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (T * F U + F U * T) i j = _
  rw [show F U = g U • keylDensity h U from rfl,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_add,Matrix.smul_apply,smul_eq_mul]

end
end TrimmedKeyl487
