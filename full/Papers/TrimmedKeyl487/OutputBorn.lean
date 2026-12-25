import Papers.TrimmedKeyl487.OutputEffect

open QIT Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm

variable {Y ι X : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (M : GeneralPOVM Y ι) (D : Kernel Y X) [IsMarkovKernel D]
    {T : CMatrix ι}

def recordDensity (M : GeneralPOVM Y ι) (T : CMatrix ι) (y : Y) :=
  (T * operatorDensity M y).trace.re

theorem recordDensityNonneg (hp : T.PosSemidef) (y : Y) :
    0 ≤ recordDensity M T y :=
  (Complex.nonneg_iff.mp (positivePair hp ((hasTraceDensity M).choose_spec.2.2.1 y))).1

theorem recordDensityMeas (T : CMatrix ι) : Measurable (recordDensity M T) :=
  (pairRe T).continuous_of_finiteDimensional.measurable.comp (hasTraceDensity M).choose_spec.1

theorem bornWithDensity (hp : T.PosSemidef) :
    bornMeasure M hp = (traceMeasure M).withDensity
      (fun y => ENNReal.ofReal (recordDensity M T y)) := by
  have hi : Integrable (operatorDensity M) (traceMeasure M) := (hasTraceDensity M).choose_spec.2.1
  have ht : Integrable (recordDensity M T) (traceMeasure M) :=
    (pairRe T).toContinuousLinearMap.integrable_comp hi
  ext S hs
  rw [bornValue M hp hs,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal ht.integrableOn (ae_of_all _ (recordDensityNonneg M hp))]
  have hh : (∫ y in S, operatorDensity M y ∂traceMeasure M) = M.effect S :=
    (hasTraceDensity M).choose_spec.2.2.2.2 _ hs
  rw [trace_mul_comm]
  unfold recordDensity
  rw [integralPairRe hi.integrableOn,hh]

theorem outputBorn (hp : T.PosSemidef) (ht : T.trace = 1) {S : Set X} (hs : MeasurableSet S) :
    (D ∘ₘ bornMeasure M hp).real S = (T * outputEffect M D S).trace.re := by
  let := bornProb M hp ht
  rw [realKernelEval D _ hs,bornWithDensity M hp,
    integral_withDensity_eq_integral_toReal_smul (recordDensityMeas M T).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    outputEffect,← integralPairRe (outputIntegrable M D hs)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (recordDensityNonneg M hp y),Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul,mul_comm]
  rfl

end
end TrimmedKeyl487
