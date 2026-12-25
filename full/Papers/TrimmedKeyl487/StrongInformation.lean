import Papers.TrimmedKeyl487.HitProcessing
import Papers.TrimmedKeyl487.StrongFamily
import Papers.TrimmedKeyl487.TailSmall

open QIT MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance 2000] Matrix.instMeasurableSpace

variable {a f R d r n : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {ε δ F : ℝ}

theorem strongInformation (E : GeneralPOVM Y (Word d n)) (hR : 0 < R) (hk : 2*R ≤ f)
    (hr : R ≤ r) (h : 2*f ≤ d) (hf : (↑(2*f):ℝ) ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R)
    (D : Kernel (Y × (Fin a → CMatrix (Fin d))) (Fin a → ℝ)) [IsMarkovKernel D]
    (hp : ∀ A, validList F A → listAccuracy E r ε ((1/65536)*δ) A (D.sectL A)) :
    let M := restrictPOVM h E
    let t : f < 2*f := by omega
    let P := plantedLaw (Fin a) M t R (256*ε)
    let Q := independentLaw (Fin a) M R
    let J := Kernel.prodMkLeft (Fin a) (originalOnTrial n h D)
    let p := (P ⊗ₘ J).real (strongEvent ε _ (Fin a))
    let v := (P ⊗ₘ J).real (pickEvent ε _ (Fin a))
    let q := (Q ⊗ₘ J).real (pickEvent ε _ (Fin a))
    let q₀ := δ/(32768*a)
    1/128 < p ∧ p ≤ v ∧ q ≤ q₀ ∧
    binaryKL p q₀ ≤ (klDiv P Q).toReal ∧
    p * Real.log (p / (Real.exp 1 * q₀)) ≤ binaryKL p q₀ ∧
    Real.log (2*a/δ)/128 ≤ p * Real.log (p / (Real.exp 1 * q₀)) := by
  let M := restrictPOVM h E
  have t : f < 2*f := by omega
  have k : R ≤ f := by omega
  let K := originalOnTrial n h D
  have hK : IsMarkovKernel K := by unfold K originalOnTrial; infer_instance
  have hh : K.sectL = readOriginal n h D.sectL := by
    funext y
    ext z S _
    rfl
  have htrial : exactTrial M t k hR h K.sectL ε ((1/65536)*δ) := by
    rw [hh]
    exact readOriginalExact E t k hR hr h hf D.sectL hp
  have hg : trialGuarantee M t k hR h K ε ((1/65536)*δ) :=
    fun x y hy => separatesExact he _ (htrial x y hy)
  obtain ⟨h₁,h₂,h₃⟩ := strongProbability M hR k h he hs hd hu ht K htrial
  have ha : 1 ≤ a := NeZero.one_le
  have htail := tailSmall ha hd hu he ht
  have hex := excludedMass (I := Fin a) k t h hR he hs
  rw [Fintype.card_fin] at hex
  have hc := separatedCross M t k hR h K he hs (by positivity) hg
  let := marginalProbability M t.le k hR
  have hq := nullHitCost _ K (hc.trans (by linarith only [hex,htail] :
    _ ≤ 2*(1/65536)*δ))
  obtain ⟨hα,hβ,_⟩ := plantedScale he hs
  obtain ⟨hQ,hP⟩ := queryLawsProb (Fin a) M t hR k hα.le (hβ.trans (by norm_num))
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (plantedKLBudget (Fin a) M hR hk he hs).2
  exact ⟨h₁.trans h₂,h₃,hq,hitProcessing _ _ (Kernel.prodMkLeft (Fin a) K)
    (pickEventMeas ε _ (Fin a)) hfin ha hd hu (h₁.trans h₂).le h₃ hq⟩

end
end TrimmedKeyl487
