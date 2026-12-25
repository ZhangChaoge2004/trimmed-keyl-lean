import Papers.TrimmedKeyl487.FlowDerivative

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem keylWeightIntegrable (g : C(FlagUnitary d,ℝ)) :
    Integrable (fun U => g U • keylDensity h U) (TKBounds.flagHaar d) :=
  (g.continuous.smul (keylContinuous h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem keylWeightIntegral (g : C(FlagUnitary d,ℝ)) :
    (∫ U, g U • keylDensity h U ∂TKBounds.flagHaar d) = keylMoment h g := by
  ext i j
  have he := ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm
    (keylWeightIntegrable h g)).symm
  refine he.trans ?_
  change (∫ U, (g U • keylDensity h U) i j ∂TKBounds.flagHaar d) = _
  simp only [Matrix.smul_apply,Complex.real_smul,keylMoment]

def keylFunctional : C(FlagUnitary d,ℝ) →ₗ[ℝ] CMatrix (ModelIndex h) where
  toFun g := keylMoment h g
  map_add' a b := by
    rw [← keylWeightIntegral,← keylWeightIntegral,← keylWeightIntegral]
    simp only [ContinuousMap.add_apply,add_smul]
    exact integral_add (keylWeightIntegrable h a) (keylWeightIntegrable h b)
  map_smul' a g := by
    rw [← keylWeightIntegral,← keylWeightIntegral]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_smul,integral_smul]
    rfl

end
end TrimmedKeyl487
