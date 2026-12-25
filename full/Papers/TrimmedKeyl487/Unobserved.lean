import Papers.TrimmedKeyl487.UniquePick

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I A B : Type} [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  (U : Measure I) (ν : Measure A) [IsProbabilityMeasure U] [IsProbabilityMeasure ν]
  (κ : Kernel A B) [IsMarkovKernel κ]

theorem unobservedIndex {S : Set ((I × A) × B)} (hs : MeasurableSet S) :
    ((U.prod ν) ⊗ₘ Kernel.prodMkLeft I κ) S =
      (U.prod (ν ⊗ₘ κ)) (MeasurableEquiv.prodAssoc.symm ⁻¹' S) := by
  rw [Measure.compProd_apply hs,Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable hs),
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun i => ?_
  rw [Measure.compProd_apply (measurable_prodMk_left (MeasurableEquiv.prodAssoc.symm.measurable hs))]
  rfl

variable [Fintype I] [Nonempty I] [MeasurableSingletonClass I] (ε : ℝ)
    (K : Kernel A (I → ℝ)) [IsMarkovKernel K]

theorem independentHit :
    (((uniformOn univ).prod ν) ⊗ₘ Kernel.prodMkLeft I K) (pickEvent ε A I) ≤
      (1 / (Fintype.card I : ℝ≥0∞)) * (ν ⊗ₘ K) (Prod.snd ⁻¹' crosses ε I) := by
  have hs := pickEventMeas ε A I
  rw [unobservedIndex _ _ _ hs,
    Measure.prod_apply_symm (MeasurableEquiv.prodAssoc.symm.measurable hs),
    ← setLIntegral_const,← lintegral_indicator (measurable_snd (crossesMeas ε I))]
  refine lintegral_mono fun p => ?_
  exact pickFraction ε I p.2

theorem independentHitReal :
    (((uniformOn univ).prod ν) ⊗ₘ Kernel.prodMkLeft I K).real (pickEvent ε A I) ≤
      (ν ⊗ₘ K).real (Prod.snd ⁻¹' crosses ε I) / Fintype.card I := by
  have hh : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := I))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top hh)
    (measure_ne_top _ _)) (independentHit ν ε K)
  rw [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,
    one_div,mul_comm,← div_eq_mul_inv] at ht
  exact ht

end
end TrimmedKeyl487
