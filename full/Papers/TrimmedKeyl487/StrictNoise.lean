import Papers.TrimmedKeyl487.GoodNoise

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {m f r : ℕ}

theorem noiseStrictSign (hm : 0 < m) (hr : 0 < r) {ρ : CMatrix (Fin m)}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hh : ρ^2 = (r:ℝ)⁻¹ • ρ) :
    (gueLaw m).real {Z | 0 < (ρ*Z).trace.re} = 1/2 := by
  have hs := map_measureReal_apply (μ := gueLaw m) (scalarReadMeasurable ρ)
    (measurableSet_Ioi (a := (0:ℝ)))
  let : NullSingletonClass (gaussianReal 0 (noiseVariance m r)) :=
    nullSingletonClass_gaussianReal (noiseVariancePositive hm hr).ne'
  rw [noiseLaw hp ht hh,
    show (gaussianReal 0 (noiseVariance m r)).real (Ioi 0) =
      (gaussianReal 0 (noiseVariance m r)).real (Ici 0) from
      congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici),
    normalSign (noiseVariancePositive hm hr)] at hs
  exact hs.symm

section
variable [NeZero m] (k : r ≤ f) (t : f < m)

def strictNoise : Set ((CMatrix (Fin m) × Rotation f) × CMatrix (Fin m)) :=
  {q | 0 < (plantedState k t q.1 * q.2).trace.re}

theorem strictNoiseMeasurable : MeasurableSet (strictNoise k t) := by
  have hm : Measurable (fun q : (CMatrix (Fin m) × Rotation f) × CMatrix (Fin m) =>
      (plantedState k t q.1 * q.2).trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
      (measurableCProduct ((plantedStateMeasurable k t).comp measurable_fst) measurable_snd)
  exact measurableSet_lt measurable_const hm

def strictGood := (Prod.fst ⁻¹' strongSignal k t) ∩ strictNoise k t

set_option maxHeartbeats 900000 in
theorem strictGoodMass [NeZero f] (hr : 0 < r) :
    ((signalLaw m f).prod (gueLaw m)).real (strictGood k t) =
      ((signalLaw m f).prod (gueLaw m)).real (goodNoise k t) := by
  rw [goodNoiseMass k t hr]
  refine intersectFixedSections (signalLaw m f) (gueLaw m) (strongSignalMeasurable k t)
    (strictNoiseMeasurable k t) ?_
  intro p
  obtain ⟨hp,ht,hh⟩ := plantedStateProperties k t hr p
  change (gueLaw m).real {Z | 0 < (plantedState k t p * Z).trace.re} = 1/2
  exact noiseStrictSign (NeZero.pos m) hr hp ht hh

end
end
end TrimmedKeyl487
