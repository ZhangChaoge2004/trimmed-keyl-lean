import Papers.TrimmedKeyl487.MatrixAverage
import Papers.TrimmedKeyl487.Regroup

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped Matrix.Norms.Operator MatrixOrder ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm
variable {Y : Type} [MeasurableSpace Y] {d n : ℕ} (M : GeneralPOVM Y (Word d n)) (b : ℕ)

def repeatDensity (y : Fin b → Y) : CMatrix (Word d (b*n)) :=
  (factorMatrix (fun i => operatorDensity M (y i))).submatrix (copiesByRun d n b) (copiesByRun d n b)

theorem repeatPositive (y : Fin b → Y) : (repeatDensity M b y).PosSemidef :=
  (factorPositive (A := fun i => operatorDensity M (y i)) fun i =>
    (hasTraceDensity M).choose_spec.2.2.1 (y i)).submatrix _

theorem repeatIntegrable :
    Integrable (repeatDensity M b) (Measure.pi fun _ => traceMeasure M) := by
  apply assembleEntries
  intro x z
  exact Integrable.fintype_prod (μ := fun _ : Fin b => traceMeasure M)
    (f := fun i y => operatorDensity M y (copiesByRun d n b x i) (copiesByRun d n b z i))
    fun i => entryIntegrable (hasTraceDensity M).choose_spec.2.1 _ _

theorem repeatRectangle (s : Fin b → Set Y) (hs : ∀ i, MeasurableSet (s i)) :
    (∫ y in univ.pi s, repeatDensity M b y ∂Measure.pi (fun _ => traceMeasure M)) =
      (factorMatrix (fun i => M.effect (s i))).submatrix (copiesByRun d n b) (copiesByRun d n b) := by
  ext x z
  rw [entryIntegral (repeatIntegrable M b).integrableOn,Measure.restrict_pi_pi]
  let X := copiesByRun d n b x
  let Z := copiesByRun d n b z
  change (∫ y : Fin b → Y, ∏ i, operatorDensity M (y i) (X i) (Z i)
    ∂Measure.pi (fun i => (traceMeasure M).restrict (s i))) = ∏ i, M.effect (s i) (X i) (Z i)
  rw [integral_fintype_prod_eq_prod (fun i y => operatorDensity M y (X i) (Z i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← entryIntegral (A := operatorDensity M) (hasTraceDensity M).choose_spec.2.1.integrableOn]
  exact congrArg (fun A : CMatrix (Word d n) => A (X i) (Z i))
    ((hasTraceDensity M).choose_spec.2.2.2.2 (s i) (hs i))

end
end TrimmedKeyl487
