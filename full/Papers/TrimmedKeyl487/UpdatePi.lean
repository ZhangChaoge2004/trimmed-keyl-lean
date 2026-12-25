import Papers.TrimmedKeyl487.MarkedPair

open MeasureTheory Set Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsProbabilityMeasure μ]

omit [MeasurableSpace X] [Fintype I] in
theorem updatePiPreimage (i : I) (s : I → Set X) :
    (fun p : (I → X) × X => update p.1 i p.2) ⁻¹' univ.pi s =
      (univ.pi (update s i univ)) ×ˢ s i := by
  ext ⟨y,x⟩
  simp only [mem_preimage,mem_prod,mem_pi,mem_univ,true_implies]
  constructor
  · intro h
    refine ⟨fun j => ?_,by simpa using h i⟩
    by_cases hj : j = i
    · subst j
      simp
    · simpa [update_of_ne hj] using h j
  · rintro ⟨h,hx⟩ j
    by_cases hj : j = i
    · subst j
      simpa using hx
    · simpa [update_of_ne hj] using h j

theorem updatePiLaw (i : I) :
    MeasurePreserving (fun p : (I → X) × X => update p.1 i p.2)
      ((Measure.pi (fun _ => μ)).prod μ) (Measure.pi (fun _ => μ)) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs),
    updatePiPreimage,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ (fun j => μ (s j)) (a := i) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => μ ((update s i univ) j)) (a := i) (Finset.mem_univ i),
    update_self,measure_univ,mul_one]
  exact congrArg (· * μ (s i)) (Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (Finset.mem_erase.mp hj).1])

theorem updatePiIntegral (i : I) {T : Set (I → X)} (ht : MeasurableSet T)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in T, g (y i) ∂Measure.pi (fun _ => μ)) =
      ∫⁻ y, ∫⁻ x in (update y i) ⁻¹' T, g x ∂μ ∂Measure.pi (fun _ => μ) := by
  let F := T.indicator (fun y => g (y i))
  have hf : Measurable F := (hg.comp (measurable_pi_apply i)).indicator ht
  have he := updatePiLaw μ i
  rw [← lintegral_indicator ht]
  calc
    (∫⁻ y, F y ∂Measure.pi (fun _ => μ)) =
        ∫⁻ p, F (update p.1 i p.2) ∂(Measure.pi (fun _ => μ)).prod μ := by
      exact (congrArg (fun ν => ∫⁻ y, F y ∂ν) he.map_eq.symm).trans (lintegral_map hf he.measurable)
    _ = _ := by
      have hm : Measurable (fun p : (I → X) × X => F (update p.1 i p.2)) := hf.comp he.measurable
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hu : Measurable (update y i) := he.measurable.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator (hu ht)]
      apply lintegral_congr
      intro x
      by_cases hx : update y i x ∈ T
      · rw [show F (update y i x) = g (update y i x i) from indicator_of_mem hx _,
          indicator_of_mem (show x ∈ update y i ⁻¹' T from hx),update_self]
      · rw [show F (update y i x) = 0 from indicator_of_notMem hx _,
          indicator_of_notMem (show x ∉ update y i ⁻¹' T from hx)]

end
end TrimmedKeyl487
