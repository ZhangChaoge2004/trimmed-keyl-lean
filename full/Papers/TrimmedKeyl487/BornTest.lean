import Papers.TrimmedKeyl487.PointBorn
import Papers.TrimmedKeyl487.TiltLaw

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

theorem densityReverseTest {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    (μ : Measure C) (ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : A → C → ℝ} {u : C → ℝ≥0∞} (hu : Measurable u)
    (hg : Measurable (fun p : A × C => g p.1 p.2)) (hn : ∀ z x, 0 ≤ g z x)
    (hi : ∀ x, Integrable (fun z => g z x) ν) (S : Set A) :
    (∫⁻ x, ENNReal.ofReal (∫ z in S, g z x ∂ν) * u x ∂μ) =
      ∫⁻ z in S, ∫⁻ x, u x ∂μ.withDensity (fun x => ENNReal.ofReal (g z x)) ∂ν := by
  have hm (x : C) : Measurable (fun z => g z x) := hg.comp (measurable_id.prodMk measurable_const)
  have hq (z : A) : Measurable (g z) := hg.comp (measurable_const.prodMk measurable_id)
  have he (x : C) : ENNReal.ofReal (∫ z in S, g z x ∂ν) * u x =
      ∫⁻ z in S, ENNReal.ofReal (g z x) * u x ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi x).integrableOn
      (Filter.Eventually.of_forall fun z => hn z x),lintegral_mul_const _ (hm x).ennreal_ofReal]
  have hf : Measurable (fun p : A × C => ENNReal.ofReal (g p.1 p.2) * u p.2) :=
    hg.ennreal_ofReal.mul (hu.comp measurable_snd)
  simp_rw [he,fun z => lintegral_withDensity_eq_lintegral_mul μ (hq z).ennreal_ofReal hu,
    Pi.mul_apply]
  exact (lintegral_lintegral_swap (f := fun z x => ENNReal.ofReal (g z x) * u x)
    hf.aemeasurable).symm

variable {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
  (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f)

include k in
theorem liftedWeightIntegrable (X : CMatrix (Fin m)) :
    Integrable (fun z => liftedWeight M t r z X) (recordPrior M r) := by
  let U := planeLift t.le (topPlane t X)
  have he (z : Record m n Y) : liftedWeight M t r z X = posteriorDensity M t.le r z U := by
    unfold liftedWeight
    rw [← projectedFrame M t.le r z U]
    unfold U
    rw [planeLiftTop]
  simp_rw [he]
  simpa only [indicator_univ] using
    (recordPriorIntegral M r _ (pointIntegrable M t.le k U MeasurableSet.univ)).1

def plantedRecordProb (S : Set (Record m n Y)) (X : CMatrix (Fin m)) :=
  ENNReal.ofReal (∫ W, ((schurRefinement M).effect S *
    tensorPowMatrix (plantedState k t (X,W)) n).trace.re ∂rotations f)

theorem liftedBornTest (hr : 0 < r) {S : Set (Record m n Y)} (hs : MeasurableSet S)
    {u : CMatrix (Fin m) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ X, plantedRecordProb M t k S X * u X ∂gueLaw m) =
      ∫⁻ z in S, ∫⁻ X, u X ∂tiltedInput M t r z ∂recordPrior M r := by
  let := marginalProbability M t.le k hr
  simp only [plantedRecordProb,fun X => liftedBorn M k t X hs]
  exact densityReverseTest (g := liftedWeight M t r) (gueLaw m) (recordPrior M r) hu
    (liftedWeightJoint M t r) (fun z => (liftedWeightBounded M t r z).lo)
    (liftedWeightIntegrable M t k) S

theorem inputBornRect (hr : 0 < r) {S : Set (Record m n Y)} (hs : MeasurableSet S)
    {T : Set (CMatrix (Fin m))} (ht : MeasurableSet T) :
    (∫⁻ X in T, plantedRecordProb M t k S X ∂gueLaw m) =
      ∫⁻ z in S, tiltedInput M t r z T ∂recordPrior M r := by
  have he := liftedBornTest M t k hr hs (u := T.indicator 1) (measurable_one.indicator ht)
  simp only [lintegral_indicator_one ht,← indicator_mul_right,Pi.one_apply,mul_one,
    lintegral_indicator ht] at he
  exact he

end
end TrimmedKeyl487
