import Papers.TrimmedKeyl487.TrialHit
import Papers.TrimmedKeyl487.TrialMean

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
  [Nonempty I] [DecidableEq I] {m f r n : ℕ} [NeZero m] [NeZero f]
  {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word m n)) (t : f < m)
  (k : r ≤ f) (hr : 0 < r) {ε c : ℝ}
  (K : Kernel (Record m n Y × (I → CMatrix (Fin m))) (I → ℝ)) [IsMarkovKernel K]

theorem trialLower {G : Set (Trial I m f)} (hg : MeasurableSet G)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (hp : ∀ j ∈ G, 1-c ≤ (K.sectL (assignedList ε j) ∘ₘ
      plantedRecords M t k hr j.2.2.1).real (picks ε j.1)) :
    (trialLaw I m f).real G - c ≤
      (plantedLaw I M t r (256*ε) ⊗ₘ Kernel.prodMkLeft I K).real (pickEvent ε _ I) := by
  rw [measureReal_def,measureReal_def,trialHit M t k hr K he hs]
  exact meanLower _ hg hc (fun _ => prob_le_one) hp

theorem trialUpper {B : Set (Trial I m f)} (hb : MeasurableSet B)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hc : 0 ≤ c)
    (hq : ∀ j ∉ B, (K.sectL j.2.1 ∘ₘ plantedRecords M t k hr j.2.2.1).real
      (crosses ε I) ≤ c) :
    (((recordPrior M r).prod (Measure.pi (fun _ : I => gueLaw m))) ⊗ₘ K).real
      (Prod.snd ⁻¹' crosses ε I) ≤ (trialLaw I m f).real B + c := by
  rw [measureReal_def,trialCross M t k hr K he hs]
  exact meanUpper _ hb hc (fun _ => prob_le_one) hq

end
end TrimmedKeyl487
