import Papers.TrimmedKeyl487.JointUpdate
import Papers.TrimmedKeyl487.PlantedKL
import Papers.TrimmedKeyl487.BornQuery

open QIT MeasureTheory Set InformationTheory ProbabilityTheory Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
    {m f n r : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y] {α : ℝ}
    (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f)
    {D : Set I} {S : Set (Record m n Y)} {T : Set (I → CMatrix (Fin m))}

omit [MeasurableSingletonClass I] in
theorem independentBornRect (hr : 0 < r) (D : Set I) (hs : MeasurableSet S)
    (T : Set (I → CMatrix (Fin m))) :
    independentLaw I M r (D ×ˢ S ×ˢ T) = uniformOn univ D *
      ((∫⁻ X, plantedRecordProb M t k S X ∂gueLaw m) *
        Measure.pi (fun _ : I => gueLaw m) T) := by
  let := marginalProbability M t.le k hr
  rw [independentLaw,jointRef,Measure.prod_prod,Measure.prod_prod,queryBornMarginal M t k hr hs]

theorem plantedBornRect [DecidableEq I] (hr : 0 < r) (hd : MeasurableSet D)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (ha : 0 ≤ α) (hu : α ≤ 1) :
    plantedLaw I M t r α (D ×ˢ S ×ˢ T) =
      ∫⁻ i in D, ∫⁻ y : I → CMatrix (Fin m), ∫⁻ X, plantedRecordProb M t k S X *
        gueLaw m {Z | update y i (α • X + Real.sqrt (1-α^2) • Z) ∈ T}
        ∂gueLaw m ∂Measure.pi (fun _ => gueLaw m) ∂uniformOn univ := by
  let := marginalProbability M t.le k hr
  rw [plantedLaw,jointTiltUpdate _ _ hd hs ht (ouPosteriorJoint M t r α)]
  refine lintegral_congr fun i => lintegral_congr fun y => ?_
  have hT : MeasurableSet (update y i ⁻¹' T) := measurable_update y ht
  refine Eq.trans ?_ (queryBornRect M t k hr hs hT ha hu).symm
  exact lintegral_congr fun z => (withDensity_apply _ hT).symm

include k in
theorem queryCommonRect (hr : 0 < r) (hd : MeasurableSet D) (hs : MeasurableSet S)
    (ha : 0 ≤ α) (hu : α ≤ 1) :
    plantedLaw I M t r α (D ×ˢ S ×ˢ univ) =
      independentLaw I M r (D ×ˢ S ×ˢ univ) := by
  let := marginalProbability M t.le k hr
  have he (z : Record m n Y) :
      (∫⁻ X, ENNReal.ofReal (ouPosterior M t r α z X) ∂gueLaw m) = 1 := by
    have h1 := (tiltedQueryProb M t k z ha hu).measure_univ
    rwa [tiltedQuery,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h1
  rw [plantedLaw,jointTiltRect _ _ hd hs MeasurableSet.univ (ouPosteriorJoint M t r α),
    independentLaw,jointRef,Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one]
  simp only [setLIntegral_univ]
  have hx (i : I) (z : Record m n Y) :
      (∫⁻ y : I → CMatrix (Fin m), ENNReal.ofReal (ouPosterior M t r α z (y i))
        ∂Measure.pi (fun _ => gueLaw m)) = 1 :=
    (evalMean _ i (u := fun x => ENNReal.ofReal (ouPosterior M t r α z x))
      (gueOuBounded (liftedWeightBounded M t r z) α).meas.ennreal_ofReal).trans (he z)
  simp only [hx,setLIntegral_const,one_mul,mul_comm]

include k in
theorem queryCommonLaw [Nonempty I] (hr : 0 < r) (ha : 0 ≤ α) (hu : α ≤ 1) :
    (plantedLaw I M t r α).map (fun p => (p.1,p.2.1)) =
      (independentLaw I M r).map (fun p => (p.1,p.2.1)) := by
  obtain ⟨hi,hp⟩ := queryLawsProb I M t hr k ha hu
  have hm : Measurable (fun p : I × Record m n Y × (I → CMatrix (Fin m)) => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  apply Measure.ext_prod
  intro D S hd hs
  rw [Measure.map_apply hm (hd.prod hs),Measure.map_apply hm (hd.prod hs)]
  have hp' : (fun p : I × Record m n Y × (I → CMatrix (Fin m)) => (p.1,p.2.1)) ⁻¹'
      (D ×ˢ S) = D ×ˢ S ×ˢ univ := by ext; simp
  rw [hp']
  exact queryCommonRect M t k hr hd hs ha hu

theorem bornExperiments [Nonempty I] [DecidableEq I] (hr : 0 < r)
    (ha : 0 ≤ α) (hu : α ≤ 1)
    (P Q : Measure (I × Record m n Y × (I → CMatrix (Fin m)))) :
    (P = plantedLaw I M t r α ∧ Q = independentLaw I M r) ↔
    ∀ (D : Set I) (S : Set (Record m n Y)) (T : Set (I → CMatrix (Fin m))),
      MeasurableSet D → MeasurableSet S → MeasurableSet T →
      P (D ×ˢ S ×ˢ T) =
        (∫⁻ i in D, ∫⁻ y : I → CMatrix (Fin m), ∫⁻ X, plantedRecordProb M t k S X *
          gueLaw m {Z | update y i (α • X + Real.sqrt (1-α^2) • Z) ∈ T}
          ∂gueLaw m ∂Measure.pi (fun _ => gueLaw m) ∂uniformOn univ) ∧
      Q (D ×ˢ S ×ˢ T) = uniformOn univ D *
        ((∫⁻ X, plantedRecordProb M t k S X ∂gueLaw m) *
          Measure.pi (fun _ : I => gueLaw m) T) := by
  obtain ⟨hi,hp⟩ := queryLawsProb I M t hr k ha hu
  constructor
  · rintro ⟨rfl,rfl⟩ D S T hd hs ht
    exact ⟨plantedBornRect M t k hr hd hs ht ha hu,independentBornRect M t k hr D hs T⟩
  · intro h
    constructor <;> symm <;> apply Measure.ext_prod₃ <;> intro D S T hd hs ht
    · exact (plantedBornRect M t k hr hd hs ht ha hu).trans (h D S T hd hs ht).1.symm
    · exact (independentBornRect M t k hr D hs T).trans (h D S T hd hs ht).2.symm

end
end TrimmedKeyl487
