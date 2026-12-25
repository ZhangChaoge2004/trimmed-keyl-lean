import Papers.TrimmedKeyl487.TrialRates

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] {ε c : ℝ}

def closeEstimates (ε : ℝ) (v : I → ℝ) := {a : I → ℝ | ∀ j, |a j - v j| ≤ ε}

theorem closeEstimatesMeas (ε : ℝ) (v : I → ℝ) : MeasurableSet (closeEstimates ε v) := by
  simp only [closeEstimates,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp
      (show Measurable (fun a : I → ℝ => a i - v i) from (measurable_pi_apply i).sub measurable_const))
      measurable_const

omit [Fintype I] in
theorem accurateHit {v : I → ℝ} {i : I} (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (hp : 1-c ≤ μ.real (closeEstimates ε v)) (h : 3*ε < v i)
    (ho : ∀ j, j ≠ i → v j ≤ ε) : 1-c ≤ μ.real (picks ε i) :=
  hp.trans (measureReal_mono (fun _ he => picksCorrect ε h ho he))

theorem accurateNoCross {v : I → ℝ} (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (hp : 1-c ≤ μ.real (closeEstimates ε v)) (ho : ∀ j, v j ≤ ε) :
    μ.real (crosses ε I) ≤ c := by
  have hs : closeEstimates ε v ⊆ (crosses ε I)ᶜ := fun _ he => noCrosses ε ho he
  have hh := hp.trans (measureReal_mono hs)
  rw [probReal_compl_eq_one_sub (crossesMeas ε I)] at hh
  linarith

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] [DecidableEq I]
  {m f r n : ℕ} [NeZero m] [NeZero f] {Y : Type} [MeasurableSpace Y]
  (M : GeneralPOVM Y (Word m n)) (t : f < m) (k : r ≤ f) (hr : 0 < r)
  (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ)) [IsMarkovKernel K]

theorem trialAccurateHit {G : Set (Trial I m f)} (hg : MeasurableSet G)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (v : Trial I m f → I → ℝ)
    (hp : ∀ j, 1-c ≤ (K.sectL (assignedList ε j) ∘ₘ plantedRecords M t k hr j.2.2.1).real
      (closeEstimates ε (v j)))
    (hG : ∀ j ∈ G, 3*ε < v j j.1 ∧ ∀ l, l ≠ j.1 → v j l ≤ ε) :
    (trialLaw I m f).real G - c ≤
      (plantedLaw I M t r (256*ε) ⊗ₘ Kernel.prodMkLeft I K).real (pickEvent ε _ I) :=
  trialLower M t k hr K hg he hs hc fun j hj =>
    accurateHit _ (hp j) (hG j hj).1 (hG j hj).2

theorem trialAccurateCross {B : Set (Trial I m f)} (hb : MeasurableSet B)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (v : Trial I m f → I → ℝ)
    (hp : ∀ j, 1-c ≤ (K.sectL j.2.1 ∘ₘ plantedRecords M t k hr j.2.2.1).real
      (closeEstimates ε (v j)))
    (hB : ∀ j ∉ B, ∀ l, v j l ≤ ε) :
    (((recordPrior M r).prod (Measure.pi (fun _ : I => gueLaw m))) ⊗ₘ K).real
      (Prod.snd ⁻¹' crosses ε I) ≤ (trialLaw I m f).real B + c :=
  trialUpper M t k hr K hb he hs hc fun j hj => accurateNoCross _ (hp j) (hB j hj)

end
end TrimmedKeyl487
