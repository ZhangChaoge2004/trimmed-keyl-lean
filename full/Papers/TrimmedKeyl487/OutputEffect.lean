import Papers.TrimmedKeyl487.BornMeasure
import Papers.TrimmedKeyl487.ProductOutput
import QIT.Core.Measurement

open QIT Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm

variable {Y ι X : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (M : GeneralPOVM Y ι) (D : Kernel Y X) [IsMarkovKernel D]

def outputEffect (S : Set X) : CMatrix ι :=
  ∫ y, (D y).real S • operatorDensity M y ∂traceMeasure M

theorem outputIntegrable {S : Set X} (hs : MeasurableSet S) :
    Integrable (fun y => (D y).real S • operatorDensity M y) (traceMeasure M) := by
  have hi : Integrable (operatorDensity M) (traceMeasure M) := (hasTraceDensity M).choose_spec.2.1
  refine hi.bdd_smul (φ := fun y => (D y).real S) 1
    (D.measurable_coe hs).ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

omit [IsMarkovKernel D] in
theorem outputPositive (S : Set X) : (outputEffect M D S).PosSemidef := by
  have hcl : ClosedIciTopology (CMatrix ι) := inferInstance
  exact Matrix.nonneg_iff_posSemidef.mp
    (@integral_nonneg _ _ _ _ _ _ _ _ _ hcl _ fun y =>
      (((hasTraceDensity M).choose_spec.2.2.1 y).smul
        (show 0 ≤ (D y).real S from measureReal_nonneg)).nonneg)

theorem outputTotal [Fintype X] [MeasurableSingletonClass X] :
    ∑ x, outputEffect M D {x} = 1 := by
  unfold outputEffect
  rw [← integral_finsetSum _ (fun x _ => outputIntegrable M D (measurableSet_singleton x))]
  have hi : (∫ y, operatorDensity M y ∂traceMeasure M) = 1 := by
    rw [← setIntegral_univ]
    exact ((hasTraceDensity M).choose_spec.2.2.2.2 _ MeasurableSet.univ).trans M.total
  simpa only [← Finset.sum_smul,sum_measureReal_singleton,Finset.coe_univ,probReal_univ,one_smul]
    using hi

def finiteOutput [Fintype X] [MeasurableSingletonClass X] : POVM X ι where
  effects x := outputEffect M D {x}
  pos x := outputPositive M D {x}
  sum_eq_one := outputTotal M D

end
end TrimmedKeyl487
