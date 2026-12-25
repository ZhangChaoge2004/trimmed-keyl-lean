import Papers.TrimmedKeyl487.GeneratedRect
import Papers.TrimmedKeyl487.PlantedRecords
import Papers.TrimmedKeyl487.BornExperiments
import Papers.TrimmedKeyl487.DrawQuery

open QIT MeasureTheory Set ProbabilityTheory Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
    (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f) (hr : 0 < r)

def drawLaw (m f : ℕ) [NeZero f] := (signalLaw m f).prod (gueLaw m)

theorem drawProb (m f : ℕ) [NeZero f] : IsProbabilityMeasure (drawLaw m f) := by
  unfold drawLaw
  infer_instance

attribute [instance] drawProb

theorem drawRecordAverage {S : Set (Record m n Y)} (hs : MeasurableSet S) :
    (∫⁻ q, plantedRecords M t k hr q.1 S ∂drawLaw m f) = recordPrior M r S := by
  have hm := Kernel.measurable_coe (plantedRecords M t k hr) hs
  have hf : Measurable (fun q : Draw m f => plantedRecords M t k hr q.1 S) := hm.comp measurable_fst
  rw [drawLaw,lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [signalLaw,lintegral_prod _ hm.aemeasurable]
  simp_rw [fun X => recordsAverage M t k hr X hs]
  exact queryBornMarginal M t k hr hs

theorem drawSubset {S : Set (Record m n Y)} (hs : MeasurableSet S)
    {B : Set (CMatrix (Fin m))} (hb : MeasurableSet B) (ε : ℝ) :
    (∫⁻ q, B.indicator (fun _ => plantedRecords M t k hr q.1 S) (drawY ε q) ∂drawLaw m f) =
      ∫⁻ X, plantedRecordProb M t k S X * gueLaw m
        {Z | (256*ε) • X + Real.sqrt (1-(256*ε)^2) • Z ∈ B} ∂gueLaw m := by
  let R : Kernel (Draw m f) (Record m n Y) :=
    (plantedRecords M t k hr).comap (fun p : Draw m f => p.1) (by fun_prop)
  let β := Real.sqrt (1-(256*ε)^2)
  have hm : Measurable (fun q : Draw m f =>
      B.indicator (fun _ => plantedRecords M t k hr q.1 S) (drawY ε q)) :=
    eventWeightMeas R (drawYMeasurable ε) hb hs
  rw [drawLaw,lintegral_prod _ hm.aemeasurable,signalLaw,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun X => ?_
  have hT : MeasurableSet {Z : CMatrix (Fin m) | (256*ε) • X + β • Z ∈ B} :=
    ((realMixMeasurable m (256*ε) β).comp measurable_prodMk_left) hb
  rw [← recordsAverage M t k hr X hs,
    ← lintegral_mul_const' _ _ (measure_ne_top (gueLaw m) _)]
  refine lintegral_congr fun W => ?_
  exact lintegral_indicator_const hT (plantedRecords M t k hr (X,W) S)

end
end TrimmedKeyl487
