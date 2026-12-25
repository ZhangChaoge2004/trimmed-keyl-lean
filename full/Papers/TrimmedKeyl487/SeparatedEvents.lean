import Papers.TrimmedKeyl487.DecoyOnly
import Papers.TrimmedKeyl487.TrialAccuracy

open QIT MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} {ε c : ℝ}

def separatesAt (ε c : ℝ) (P : Measure (I → ℝ)) (x : I → ℝ) : Prop :=
  ∃ v : I → ℝ, 1-c ≤ P.real (closeEstimates ε v) ∧
    ∀ i, (4*ε < x i → 3*ε < v i) ∧ (x i ≤ ε → v i ≤ ε)

theorem separatesExact (he : 0 < ε) {x : I → ℝ} (P : Measure (I → ℝ))
    (hp : 1-c ≤ P.real (closeEstimates ε x)) : separatesAt ε c P x :=
  ⟨x,hp,fun _ => ⟨by intro hh; linarith,id⟩⟩

theorem separatesApprox (he : 0 < ε) {x v : I → ℝ} (P : Measure (I → ℝ))
    (hp : 1-c ≤ P.real (closeEstimates ε v))
    (hv : ∀ i, |v i - (7/8)*x i| ≤ ε/8) : separatesAt ε c P x := by
  refine ⟨v,hp,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := abs_le.mp (hv i)
  constructor <;> intro hx <;> linarith

theorem separatesPick {x : I → ℝ} {i : I} (P : Measure (I → ℝ)) [IsProbabilityMeasure P]
    (hp : separatesAt ε c P x) (h : 4*ε < x i) (ho : ∀ l, l ≠ i → x l ≤ ε) :
    1-c ≤ P.real (picks ε i) := by
  obtain ⟨v,hv,hs⟩ := hp
  exact accurateHit P hv ((hs i).1 h) fun l hl => (hs l).2 (ho l hl)

variable [Fintype I]

theorem separatesNull {x : I → ℝ} (P : Measure (I → ℝ)) [IsProbabilityMeasure P]
    (hp : separatesAt ε c P x) (ho : ∀ l, x l ≤ ε) :
    P.real (crosses ε I) ≤ c := by
  obtain ⟨v,hv,hs⟩ := hp
  exact accurateNoCross P hv fun i => (hs i).2 (ho i)

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [DecidableEq I]
  {m f r d n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
  (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f) (hr : 0 < r)
  (h : m ≤ d) (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ)) [IsMarkovKernel K]

def trialGuarantee (ε c : ℝ) : Prop :=
  ∀ (q : Draw m f) (y : I → CMatrix (Fin m)), (∀ l, (y l).IsHermitian) →
    separatesAt ε c (K.sectL y ∘ₘ plantedRecords M t k hr q.1)
      (fun l => trialValue k t h q (y l))

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [DecidableEq I] [NeZero f]
    [Fintype I] in
theorem outsideExcluded {j : Trial I m f} (hj : j ∉ excludedSamples k t h I ε) :
    j ∈ hermTrial I m f ε ∧ ∀ l, trialValue k t h j.2.2 (j.2.1 l) ≤ ε := by
  have hh := not_or.mp hj
  refine ⟨not_not.mp hh.2,fun l => ?_⟩
  have hu : j ∉ largeDecoy k t h ε l := fun hl => hh.1 (mem_iUnion_of_mem l hl)
  exact (le_abs_self _).trans (not_lt.mp hu)

theorem separatedHit (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (hp : trialGuarantee M t k hr h K ε c) :
    (trialLaw I m f).real (signalTrials k t h I ε) - c ≤
      (plantedLaw I M t r (256*ε) ⊗ₘ Kernel.prodMkLeft I K).real (pickEvent ε _ I) := by
  refine trialLower M t k hr K (signalTrialsMeas k t h ε) he hs hc fun j hj => ?_
  obtain ⟨hh,ho⟩ := outsideExcluded t k h hj.2
  refine separatesPick _ (hp j.2.2 _ (hermTrialAssigned hh)) ?_ (fun l hl => ?_)
  · rw [assignedList,update_self]
    exact hj.1
  · rw [assignedList,update_of_ne hl]
    exact ho l

theorem separatedCross (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (hp : trialGuarantee M t k hr h K ε c) :
    (((recordPrior M r).prod (Measure.pi (fun _ : I => gueLaw m))) ⊗ₘ K).real
      (Prod.snd ⁻¹' crosses ε I) ≤ (trialLaw I m f).real (excludedSamples k t h I ε) + c := by
  refine trialUpper M t k hr K (excludedMeas k t h ε) he hs hc fun j hj => ?_
  obtain ⟨hh,ho⟩ := outsideExcluded t k h hj
  exact separatesNull _ (hp j.2.2 j.2.1 hh.2) ho

end
end TrimmedKeyl487
