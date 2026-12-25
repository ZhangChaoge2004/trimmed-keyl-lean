import Papers.TrimmedKeyl487.TrialLaw
import Papers.TrimmedKeyl487.SignalSeparation

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

theorem sectionMass {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : Set (A × C)} (hb : MeasurableSet B) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y, μ.real ((fun x => (x,y)) ⁻¹' B) ≤ a) :
    (μ.prod ν).real B ≤ a := by
  have hh (y : C) : μ ((fun x => (x,y)) ⁻¹' B) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h y)
  rw [measureReal_def,Measure.prod_apply_symm hb]
  have he := lintegral_mono (μ := ν) (g := fun _ => ENNReal.ofReal a) hh
  rw [lintegral_const,measure_univ,mul_one] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal ha)

theorem preserveReal {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure C} {g : A → C} (hh : MeasurePreserving g μ ν)
    {B : Set C} (hb : MeasurableSet B) : μ.real (g ⁻¹' B) = ν.real B := by
  rw [measureReal_def,← Measure.map_apply hh.measurable hb,hh.map_eq]
  rfl

variable {I : Type} [Fintype I] [MeasurableSpace I] [Nonempty I]
    {d m f r : ℕ} [NeZero m] [NeZero f] (k : r ≤ f) (t : f < m) (h : m ≤ d)

def trialValue (q : Draw m f) (X : CMatrix (Fin m)) :=
  (zeroPad h (plantedState k t q.1) * plantedQuery h X).trace.re

omit [NeZero f] in
theorem trialValueMeas : Measurable (fun p : CMatrix (Fin m) × Draw m f =>
    trialValue k t h p.2 p.1) :=
  (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
    (measurableCProduct ((zeroPadContinuous h).measurable.comp
      ((plantedStateMeasurable k t).comp measurable_snd.fst))
      ((plantedContinuous h).measurable.comp measurable_fst))

omit [NeZero m] in
theorem trialDraw :
    MeasurePreserving (fun p : Trial I m f => p.2.2) (trialLaw I m f) (drawLaw m f) :=
  measurePreserving_snd.comp measurePreserving_snd

omit [NeZero m] in
theorem decoyDraw (l : I) :
    MeasurePreserving (fun p : Trial I m f => (p.2.1 l,p.2.2))
      (trialLaw I m f) ((gueLaw m).prod (drawLaw m f)) := by
  have hh := (measurePreserving_eval (fun _ : I => gueLaw m) l).prod
    (MeasurePreserving.id (drawLaw m f))
  exact hh.comp measurePreserving_snd

def largeDecoy (ε : ℝ) (l : I) : Set (Trial I m f) :=
  {j | ε < |trialValue k t h j.2.2 (j.2.1 l)|}

theorem largeDecoyMeas (ε : ℝ) (l : I) : MeasurableSet (largeDecoy k t h ε l) :=
  (decoyDraw (m := m) (f := f) l).measurable
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (trialValueMeas k t h)))

theorem largeDecoyTail (hr : 0 < r) {ε : ℝ} (he : 0 ≤ ε) (l : I) :
    (trialLaw I m f).real (largeDecoy k t h ε l) ≤
      2 * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  have hb : MeasurableSet {p : CMatrix (Fin m) × Draw m f | ε < |trialValue k t h p.2 p.1|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (trialValueMeas k t h))
  exact (preserveReal (decoyDraw l) hb).trans_le
    (sectionMass _ _ hb (by positivity) fun q => independentPlantedTail h k t hr q.1 he)

end
end TrimmedKeyl487
