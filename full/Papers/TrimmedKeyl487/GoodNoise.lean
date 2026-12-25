import Papers.TrimmedKeyl487.NoiseLaw

open QIT Matrix MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

theorem jointRealSections {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν] {T : Set (A × B)}
    (ht : MeasurableSet T) :
    (μ.prod ν).real T = ∫ a, ν.real (Prod.mk a ⁻¹' T) ∂μ := by
  simp only [measureReal_def]
  rw [Measure.prod_apply ht,integral_toReal (measurable_measure_prodMk_left ht).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

theorem intersectFixedSections {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set A} {T : Set (A × B)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {c : ℝ} (hc : ∀ a, ν.real (Prod.mk a ⁻¹' T) = c) :
    (μ.prod ν).real ((Prod.fst ⁻¹' S) ∩ T) = μ.real S * c := by
  rw [jointRealSections μ ν ((measurable_fst hs).inter ht)]
  have he (a : A) : ν.real (Prod.mk a ⁻¹' ((Prod.fst ⁻¹' S) ∩ T)) =
      S.indicator (fun _ => c) a := by
    by_cases ha : a ∈ S
    · have he' : Prod.mk a ⁻¹' ((Prod.fst ⁻¹' S) ∩ T) = Prod.mk a ⁻¹' T := by
        ext b
        simp [ha]
      rw [he',hc,indicator_of_mem ha]
    · have he' : Prod.mk a ⁻¹' ((Prod.fst ⁻¹' S) ∩ T) = (∅ : Set B) := by
        ext b
        simp [ha]
      rw [he',measureReal_empty,indicator_of_notMem ha]
  simp only [he,integral_indicator_const _ hs,smul_eq_mul]

section
variable {m f r : ℕ} [NeZero m] (k : r ≤ f) (t : f < m)

def positiveNoise : Set ((CMatrix (Fin m) × Rotation f) × CMatrix (Fin m)) :=
  {q | 0 ≤ (plantedState k t q.1 * q.2).trace.re}

theorem positiveNoiseMeasurable : MeasurableSet (positiveNoise k t) := by
  have hm : Measurable (fun q : (CMatrix (Fin m) × Rotation f) × CMatrix (Fin m) =>
      (plantedState k t q.1 * q.2).trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
      (measurableCProduct ((plantedStateMeasurable k t).comp measurable_fst) measurable_snd)
  exact measurableSet_le measurable_const hm

def strongSignal : Set (CMatrix (Fin m) × Rotation f) := {p | 1/4 ≤ signal k t p}

theorem strongSignalMeasurable : MeasurableSet (strongSignal k t) :=
  measurableSet_le measurable_const (signalMeasurable k t)

def goodNoise := (Prod.fst ⁻¹' strongSignal k t) ∩ positiveNoise k t

theorem goodNoiseMeasurable : MeasurableSet (goodNoise k t) :=
  (measurable_fst (strongSignalMeasurable k t)).inter (positiveNoiseMeasurable k t)

set_option maxHeartbeats 900000 in
theorem goodNoiseMass [NeZero f] (hr : 0 < r) :
    ((signalLaw m f).prod (gueLaw m)).real (goodNoise k t) =
      (signalLaw m f).real (strongSignal k t) * (1/2) := by
  refine intersectFixedSections (signalLaw m f) (gueLaw m) (strongSignalMeasurable k t)
    (positiveNoiseMeasurable k t) ?_
  intro p
  obtain ⟨hp,ht,hh⟩ := plantedStateProperties k t hr p
  change (gueLaw m).real {Z | 0 ≤ (plantedState k t p * Z).trace.re} = 1/2
  exact noiseSign (NeZero.pos m) hr hp ht hh

end

theorem goodNoiseLower {f r : ℕ} (k : r ≤ f) (hr : 0 < r) :
    letI : NeZero f := ⟨by omega⟩
    letI : NeZero (2*f) := ⟨by omega⟩
    let u : f < 2*f := by omega
    1/64 ≤ ((signalLaw (2*f) f).prod (gueLaw (2*f))).real (goodNoise k u) := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  dsimp only
  rw [goodNoiseMass _ _ hr]
  have hs : 1/32 ≤ (signalLaw (2*f) f).real (strongSignal k (by omega)) := signalMass k hr
  linarith

end
end TrimmedKeyl487
