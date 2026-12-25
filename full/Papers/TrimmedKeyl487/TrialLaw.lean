import Papers.TrimmedKeyl487.DrawAverage

open QIT MeasureTheory Set ProbabilityTheory Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

abbrev Trial (I : Type) (m f : ℕ) := I × (I → CMatrix (Fin m)) × Draw m f

def trialLaw (I : Type) [MeasurableSpace I] [Fintype I] (m f : ℕ) [NeZero f] :
    Measure (Trial I m f) :=
  (uniformOn univ).prod ((Measure.pi (fun _ : I => gueLaw m)).prod (drawLaw m f))

variable {I : Type} [MeasurableSpace I] [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]

omit [MeasurableSingletonClass I] [NeZero m] in
theorem trialProb : IsProbabilityMeasure (trialLaw I m f) := by
  unfold trialLaw
  infer_instance

attribute [instance] trialProb

def assignedList [DecidableEq I] (ε : ℝ) (p : Trial I m f) := update p.2.1 p.1 (drawY ε p.2.2)

omit [Nonempty I] [NeZero m] [NeZero f] in
theorem assignedListMeas [DecidableEq I] (ε : ℝ) :
    Measurable (assignedList (I := I) (m := m) (f := f) ε) := by
  refine measurable_from_prod_countable_right fun i => ?_
  exact (measurable_update' (a := i) (X := fun _ : I => CMatrix (Fin m))).comp (measurable_fst.prodMk ((drawYMeasurable ε).comp measurable_snd))

variable (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f) (hr : 0 < r)

def trialKernel (I : Type) [MeasurableSpace I] : Kernel (Trial I m f) (Record m n Y) :=
  (plantedRecords M t k hr).comap (fun p : Trial I m f => p.2.2.1) (by fun_prop)

omit [Fintype I] [Nonempty I] [MeasurableSingletonClass I] [NeZero f] in
theorem trialMarkov : IsMarkovKernel (trialKernel M t k hr I) := by
  unfold trialKernel
  infer_instance

attribute [instance] trialMarkov

omit [MeasurableSingletonClass I] in
theorem trialRect (L : Trial I m f → (I → CMatrix (Fin m))) (hl : Measurable L)
    {D : Set I} {S : Set (Record m n Y)} {T : Set (I → CMatrix (Fin m))}
    (hd : MeasurableSet D) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    viewLaw (trialLaw I m f) (trialKernel M t k hr I) Prod.fst L (D ×ˢ S ×ˢ T) =
      ∫⁻ i in D, ∫⁻ y, ∫⁻ q, T.indicator (fun _ => plantedRecords M t k hr q.1 S)
        (L (i,y,q)) ∂drawLaw m f ∂Measure.pi (fun _ => gueLaw m) ∂uniformOn univ := by
  let R : Kernel (Draw m f) (Record m n Y) :=
    (plantedRecords M t k hr).comap (fun p : Draw m f => p.1) (by fun_prop)
  exact generatedRect (uniformOn univ) _ _ R _ hl hd hs ht

end
end TrimmedKeyl487
