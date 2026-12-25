import Papers.TrimmedKeyl487.ProductKernel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (b : ℕ)
    (K : Kernel X Y) [IsMarkovKernel K]

theorem realKernelEval (μ : Measure X) [IsProbabilityMeasure μ] {s : Set Y}
    (hs : MeasurableSet s) :
    (K ∘ₘ μ).real s = ∫ x, (K x).real s ∂μ := by
  simp only [measureReal_def]
  rw [Measure.bind_apply hs K.measurable.aemeasurable,
    integral_toReal (K.measurable_coe hs).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

theorem productOutput (μ : Measure X) [IsProbabilityMeasure μ] :
    productKernel b K ∘ₘ Measure.pi (fun _ => μ) =
      Measure.pi (fun _ : Fin b => K ∘ₘ μ) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  change (_ ∘ₘ _ : Measure (Fin b → Y)).real _ = ∏ i, (K ∘ₘ μ).real (s i)
  rw [realKernelEval _ _ (MeasurableSet.univ_pi hs)]
  have hh (x : Fin b → X) : (productKernel b K x).real (univ.pi s) =
      ∏ i, (K (x i)).real (s i) := by
    change ((Measure.pi (fun i => K (x i))) _).toReal = _
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    rfl
  simp_rw [hh,realKernelEval _ _ (hs _)]
  exact integral_fintype_prod_eq_prod (fun i x => (K x).real (s i))

end
end TrimmedKeyl487
