import Papers.TrimmedKeyl487.UpdatePi
import Papers.TrimmedKeyl487.JointTilt

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {A X I : Type} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {S : Set A} {T : Set (I → X)} {w : A → X → ℝ}

theorem updateSectionMeas [DecidableEq I] (i : I) (ht : MeasurableSet T)
    (hw : Measurable (fun p : A × X => w p.1 p.2)) :
    Measurable (fun p : A × (I → X) =>
      ∫⁻ x in (update p.2 i) ⁻¹' T, ENNReal.ofReal (w p.1 x) ∂μ) := by
  let L : Set ((A × (I → X)) × X) := {p | update p.1.2 i p.2 ∈ T}
  have hm : Measurable (fun p : (A × (I → X)) × X => update p.1.2 i p.2) :=
    measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)
  have hl : MeasurableSet L := hm ht
  have hg : Measurable (fun p : (A × (I → X)) × X => ENNReal.ofReal (w p.1.1 p.2)) :=
    hw.ennreal_ofReal.comp (measurable_fst.fst.prodMk measurable_snd)
  convert (hg.indicator hl).lintegral_prod_right' (ν := μ) using 1
  funext p
  exact (lintegral_indicator ((measurable_update p.2 (a := i)) ht)
    (fun x => ENNReal.ofReal (w p.1 x))).symm

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] {D : Set I}

theorem jointTiltRect (hd : MeasurableSet D) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hw : Measurable (fun p : A × X => w p.1 p.2)) :
    jointTilt I ν μ w (D ×ˢ S ×ˢ T) =
    ∫⁻ i in D, ∫⁻ z in S, ∫⁻ y in T, ENNReal.ofReal (w z (y i))
      ∂Measure.pi (fun _ => μ) ∂ν ∂uniformOn univ := by
  have hm : Measurable (fun p : I × A × (I → X) => ENNReal.ofReal (w p.2.1 (p.2.2 p.1))) :=
    hw.ennreal_ofReal.comp markedMeas
  rw [jointTilt,jointRef,withDensity_apply _ (hd.prod (hs.prod ht)),setLIntegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun i => ?_
  exact setLIntegral_prod _ (show Measurable (fun p : A × (I → X) =>
    ENNReal.ofReal (w p.1 (p.2 i))) from hm.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem jointTiltUpdate [DecidableEq I] (hd : MeasurableSet D) (hs : MeasurableSet S)
    (ht : MeasurableSet T) (hw : Measurable (fun p : A × X => w p.1 p.2)) :
    jointTilt I ν μ w (D ×ˢ S ×ˢ T) =
    ∫⁻ i in D, ∫⁻ y, ∫⁻ z in S, ∫⁻ x in (update y i) ⁻¹' T, ENNReal.ofReal (w z x)
      ∂μ ∂ν ∂Measure.pi (fun _ => μ) ∂uniformOn univ := by
  rw [jointTiltRect ν μ hd hs ht hw]
  refine lintegral_congr fun i => ?_
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun (z : A) (y : I → X) =>
    ∫⁻ x in (update y i) ⁻¹' T, ENNReal.ofReal (w z x) ∂μ)
    (updateSectionMeas μ i ht hw).aemeasurable)
  exact lintegral_congr fun z => updatePiIntegral μ i ht
    (g := fun x => ENNReal.ofReal (w z x)) (hw.ennreal_ofReal.comp
      (measurable_const.prodMk measurable_id))

end
end TrimmedKeyl487
