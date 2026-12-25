import Papers.TrimmedKeyl487.PlantedRecords
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped Matrix.Norms.Operator MatrixOrder ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y] {μ : Measure Y}

omit [DecidableEq ι] in
theorem entryIntegrable {A : Y → CMatrix ι} (ha : Integrable A μ) (i j : ι) :
    Integrable (fun y => A y i j) μ :=
  (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integrable_comp ha

omit [DecidableEq ι] in
theorem entryIntegral {A : Y → CMatrix ι} (ha : Integrable A μ) (i j : ι) :
    (∫ y, A y ∂μ) i j = ∫ y, A y i j ∂μ :=
  ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm ha).symm

omit [DecidableEq ι] in
theorem assembleEntries {A : Y → CMatrix ι}
    (ha : ∀ i j, Integrable (fun y => A y i j) μ) : Integrable A μ := by
  let L : (ι → ι → ℂ) →ₗ[ℂ] CMatrix ι := (Matrix.ofLinearEquiv ℂ).toLinearMap
  have hi : Integrable (fun y i j => A y i j) μ :=
    integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr (ha i)
  exact L.toContinuousLinearMap.integrable_comp hi

end
end TrimmedKeyl487
