import Papers.TrimmedKeyl487.TiltOutput

open QIT MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r n : ℕ} {Y : Type} [MeasurableSpace Y] {α : ℝ}
  (M : GeneralPOVM Y (Word m n)) (t : f < m)

def tiltedInput (r : ℕ) (z : Record m n Y) :=
  (gueLaw m).withDensity (fun X => ENNReal.ofReal (liftedWeight M t r z X))

def tiltedQuery (r : ℕ) (α : ℝ) (z : Record m n Y) :=
  (gueLaw m).withDensity (fun Y => ENNReal.ofReal (ouPosterior M t r α z Y))

theorem tiltedQueryLaw (r : ℕ) (z : Record m n Y) (ha : 0 ≤ α) (hu : α ≤ 1) :
    ((tiltedInput M t r z).prod (gueLaw m)).map (mixInput α (Real.sqrt (1-α^2))) =
      tiltedQuery M t r α z :=
  tiltGUE (liftedWeightBounded M t r z) ha hu

theorem tiltedInputMeasurable (r : ℕ) {T : Set (CMatrix (Fin m))} (hT : MeasurableSet T) :
    Measurable (fun z => tiltedInput M t r z T) := by
  simp only [tiltedInput,withDensity_apply _ hT]
  exact (liftedWeightJoint M t r).ennreal_ofReal.lintegral_prod_right'

theorem tiltedQueryMeasurable (r : ℕ) (α : ℝ) {T : Set (CMatrix (Fin m))}
    (hT : MeasurableSet T) :
    Measurable (fun z => tiltedQuery M t r α z T) := by
  simp only [tiltedQuery,withDensity_apply _ hT]
  exact (ouPosteriorJoint M t r α).ennreal_ofReal.lintegral_prod_right'

variable [NeZero m]

theorem tiltedInputProb (k : r ≤ f) (z : Record m n Y) : IsProbabilityMeasure (tiltedInput M t r z) := by
  have hw := liftedWeightBounded M t r z
  constructor
  rw [tiltedInput,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (weightIntegrable hw _) (Filter.Eventually.of_forall hw.lo),
    liftedWeightMass M t k,ENNReal.ofReal_one]

theorem tiltedQueryProb (k : r ≤ f) (z : Record m n Y) (ha : 0 ≤ α) (hu : α ≤ 1) :
    IsProbabilityMeasure (tiltedQuery M t r α z) := by
  let := tiltedInputProb M t k z
  rw [← tiltedQueryLaw M t r z ha hu]
  constructor
  rw [Measure.map_apply (realMixMeasurable m _ _) MeasurableSet.univ,preimage_univ,measure_univ]

theorem tiltedInputProject (r : ℕ) (z : Record m n Y) :
    (tiltedInput M t r z).map (topPlane t) = posteriorLaw M t.le r z := by
  ext T hT
  have hm := (projectedContinuous M f r z).measurable.ennreal_ofReal
  rw [tiltedInput,Measure.map_apply (topMeasurable t) hT,withDensity_apply _ (topMeasurable t hT),
    posteriorLaw,withDensity_apply _ hT,← topHaar t,setLIntegral_map hT hm (topMeasurable t)]
  rfl

end
end TrimmedKeyl487
