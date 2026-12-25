import Mathlib.Probability.Kernel.Composition.MeasureComp

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {J I A C B : Type} [MeasurableSpace J] [MeasurableSpace I] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace B]
    (μ : Measure J) [IsProbabilityMeasure μ] (R : Kernel J A) [IsMarkovKernel R]
    (idx : J → I) (L : J → C)

def recordView (p : J × A) := (idx p.1,p.2,L p.1)

theorem recordViewMeas (hi : Measurable idx) (hl : Measurable L) : Measurable (recordView (A := A) idx L) :=
  (hi.comp measurable_fst).prodMk (measurable_snd.prodMk (hl.comp measurable_fst))

def viewLaw : Measure (I × A × C) := (μ ⊗ₘ R).map (recordView idx L)

theorem viewProb (hi : Measurable idx) (hl : Measurable L) :
    IsProbabilityMeasure (viewLaw μ R idx L) := by
  constructor
  rw [viewLaw,Measure.map_apply (recordViewMeas idx L hi hl) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem viewRect (hi : Measurable idx) (hl : Measurable L)
    {D : Set I} {S : Set A} {T : Set C} (hd : MeasurableSet D) (hs : MeasurableSet S)
    (ht : MeasurableSet T) :
    viewLaw μ R idx L (D ×ˢ S ×ˢ T) =
      ∫⁻ j, D.indicator (fun _ => T.indicator (fun _ => R j S) (L j)) (idx j) ∂μ := by
  rw [viewLaw,Measure.map_apply (recordViewMeas idx L hi hl) (hd.prod (hs.prod ht)),
    Measure.compProd_apply (recordViewMeas idx L hi hl (hd.prod (hs.prod ht)))]
  refine lintegral_congr fun j => ?_
  by_cases hi' : idx j ∈ D <;> by_cases hl' : L j ∈ T
  · rw [indicator_of_mem hi',indicator_of_mem hl']
    congr 1
    ext a
    simp [recordView,hi',hl']
  all_goals
    have he : Prod.mk j ⁻¹' (recordView (A := A) idx L ⁻¹' (D ×ˢ S ×ˢ T)) = ∅ := by
      ext a
      simp [recordView,hi',hl']
    simp [he,hi',hl']

theorem viewPayoff (hi : Measurable idx) (hl : Measurable L)
    (K : Kernel (A × C) B) [IsMarkovKernel K]
    {E : Set (I × B)} (he : MeasurableSet E) :
    ((viewLaw μ R idx L) ⊗ₘ Kernel.prodMkLeft I K)
      ((fun p => (p.1.1,p.2)) ⁻¹' E) =
      ∫⁻ j, (K.sectL (L j) ∘ₘ R j) (Prod.mk (idx j) ⁻¹' E) ∂μ := by
  have h := viewProb μ R idx L hi hl
  have hs : MeasurableSet ((fun p : (I × A × C) × B => (p.1.1,p.2)) ⁻¹' E) :=
    (measurable_fst.fst.prodMk measurable_snd) he
  have hf := Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkLeft I K) hs
  rw [Measure.compProd_apply hs,viewLaw,lintegral_map hf (recordViewMeas idx L hi hl)]
  refine (Measure.lintegral_compProd (μ := μ) (κ := R)
    (hf.comp (recordViewMeas idx L hi hl))).trans ?_
  refine lintegral_congr fun j => ?_
  rw [Measure.bind_apply (measurable_prodMk_left he) (K.sectL (L j)).measurable.aemeasurable]
  rfl

end
end TrimmedKeyl487
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem eventWeightMeas {A C J : Type} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace J] (R : Kernel J A)
    {L : J → C} (hl : Measurable L) {T : Set C} (ht : MeasurableSet T)
    {S : Set A} (hs : MeasurableSet S) :
    Measurable (fun j => T.indicator (fun _ => R j S) (L j)) := by
  convert (Kernel.measurable_coe R hs).indicator (hl ht) using 1
  funext j
  by_cases hj : L j ∈ T
  · rw [indicator_of_mem hj,indicator_of_mem (show j ∈ L ⁻¹' T from hj)]
  · rw [indicator_of_notMem hj,indicator_of_notMem (show j ∉ L ⁻¹' T from hj)]

theorem generatedRect {I A C Z : Type} [MeasurableSpace I] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Z] (U : Measure I) (π : Measure C) (μ : Measure Z)
    [IsProbabilityMeasure U] [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (R : Kernel Z A) [IsMarkovKernel R] (L : I × C × Z → C) (hl : Measurable L)
    {D : Set I} {S : Set A} {T : Set C} (hd : MeasurableSet D) (hs : MeasurableSet S)
    (ht : MeasurableSet T) :
    viewLaw (U.prod (π.prod μ)) (R.comap (fun p : I × C × Z => p.2.2) (by fun_prop)) Prod.fst L (D ×ˢ S ×ˢ T) =
      ∫⁻ i in D, ∫⁻ y, ∫⁻ z, T.indicator (fun _ => R z S) (L (i,y,z)) ∂μ ∂π ∂U := by
  let R' : Kernel (I × C × Z) A := R.comap (fun p => p.2.2) (by fun_prop)
  have ht' := eventWeightMeas R' hl ht hs
  have hm : Measurable (fun p : I × C × Z =>
      D.indicator (fun _ => T.indicator (fun _ => R' p S) (L p)) p.1) := by
    convert ht'.indicator (measurable_fst hd) using 1
    funext p
    by_cases hp : p.1 ∈ D
    · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ Prod.fst ⁻¹' D from hp)]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ Prod.fst ⁻¹' D from hp)]
  rw [viewRect _ R' _ _ measurable_fst hl hd hs ht,lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator hd]
  refine lintegral_congr fun i => ?_
  by_cases h : i ∈ D
  · simp only [indicator_of_mem h]
    exact lintegral_prod _ (show Measurable (fun p : C × Z =>
      T.indicator (fun _ => R' (i,p) S) (L (i,p))) from ht'.comp measurable_prodMk_left).aemeasurable
  · simp only [indicator_of_notMem h,lintegral_zero]

end
end TrimmedKeyl487
