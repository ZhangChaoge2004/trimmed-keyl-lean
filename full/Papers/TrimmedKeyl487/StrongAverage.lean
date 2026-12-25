import Papers.TrimmedKeyl487.StrongTrial
import Papers.TrimmedKeyl487.TailSmall
import Papers.TrimmedKeyl487.PlantedKL

open QIT MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {a f R n d : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {ε δ : ℝ}

theorem strongAverageBound (E : GeneralPOVM Y (Word (2*f) n))
    (hR : 0 < R) (k : R ≤ f) (h : 2*f ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R)
    (K : (Fin a → CMatrix (Fin (2*f))) → Kernel (Record (2*f) n Y) (Fin a → ℝ))
    (hK : ∀ y, IsMarkovKernel (K y))
    (hp : exactTrial E (show f < 2*f by omega) k hR h K ε ((1/65536)*δ)) :
    3/256 - 2*(1/65536)*δ <
      (strongAverage E (show f < 2*f by omega) k hR K ε).toReal := by
  have t : f < 2*f := by omega
  have h1 := strongMean E t k hR h K hK (by positivity : 0 ≤ (1/65536)*δ) hp
  have h2 := signalTrialsMass (I := Fin a) k hR h he hs
  rw [Fintype.card_fin] at h2
  exact lt_of_lt_of_le (by linarith only [h2,tailSmall (NeZero.one_le (n:=a)) hd hu he ht]) h1

theorem strongProbability (E : GeneralPOVM Y (Word (2*f) n))
    (hR : 0 < R) (k : R ≤ f) (h : 2*f ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R)
    (K : Kernel (Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f)))) (Fin a → ℝ))
    [IsMarkovKernel K]
    (hp : exactTrial E (show f < 2*f by omega) k hR h K.sectL ε ((1/65536)*δ)) :
    let μ := plantedLaw (Fin a) E (show f < 2*f by omega) R (256*ε) ⊗ₘ Kernel.prodMkLeft (Fin a) K
    1/128 < 3/256 - 2*(1/65536)*δ ∧
    3/256 - 2*(1/65536)*δ < μ.real (strongEvent ε _ (Fin a)) ∧
      μ.real (strongEvent ε _ (Fin a)) ≤ μ.real (pickEvent ε _ (Fin a)) := by
  have t : f < 2*f := by omega
  have hα := plantedScale he hs
  have hP := (queryLawsProb (Fin a) E t hR k hα.1.le
    (hα.2.1.trans (by norm_num : (1:ℝ)/4 ≤ 1))).2
  refine ⟨hitRateLower hu,?_,measureReal_mono (fun z hz => strongPickSubset ε he _ hz)⟩
  rw [measureReal_def,strongView E t k hR K he hs]
  exact strongAverageBound E hR k h he hs hd hu ht K.sectL (fun _ => inferInstance) hp

end
end TrimmedKeyl487
