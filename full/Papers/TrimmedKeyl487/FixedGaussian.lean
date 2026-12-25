import Papers.TrimmedKeyl487.GaussianTest
import Papers.TrimmedKeyl487.SmallInformation

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {d f n r R a : ℕ} {F ε δ : ℝ} {Y : Type} [MeasurableSpace Y]

theorem trialGaussian [NeZero a] [NeZero f] [NeZero (2*f)]
    (M : GeneralPOVM Y (Word (2*f) n)) (hr : 0 < r)
    (hk : 2*r ≤ f) (h : 2*f ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hd : 0 < δ) (hu : δ ≤ 1/3)
    (htail : 2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * r * ε^2 / 2) ≤ (1/65536)*δ)
    (K : Kernel (Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f)))) (Fin a → ℝ)) [IsMarkovKernel K]
    (hg : trialGuarantee M (show f < 2*f by omega) (show r ≤ f by omega)
      hr h K ε ((1/65536)*δ)) :
    Nonempty (GaussianTest (Record (2*f) n Y) a n f r ε δ) := by
  have k : r ≤ f := by omega
  have t : f < 2*f := by omega
  have hc : 0 ≤ (1/65536)*δ := by positivity
  have h1 := separatedHit M t k hr h K he hs hc hg
  have h2 := separatedCross M t k hr h K he hs hc hg
  have h3 := signalTrialsMass (I := Fin a) k hr h he hs
  have h4 := excludedMass (I := Fin a) k t h hr he hs
  rw [Fintype.card_fin] at h3 h4
  let := marginalProbability M t.le k hr
  have h5 := witnessedTest M hr hk he hs hd hu K
    ((hitRateLower hu).le.trans (le_trans (by linarith only [h3,htail]) h1))
    (nullHitCost _ K (h2.trans (by linarith only [h4,htail])))
  exact ⟨h5.choose⟩

theorem fixedGaussian (M : GeneralPOVM Y (Word d n)) (ha : 1 ≤ a)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hp : fixedSuccess M r a F ε ((1/65536)*δ))
    (f R : ℕ) (hf : 2*(f:ℝ) ≤ F) (h : 2*f ≤ d) (hR : 1 ≤ R) (hr : R ≤ r)
    (hRf : (R:ℝ) ≤ (f:ℝ)/2) (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R) :
    Nonempty (GaussianTest (Record (2*f) n Y) a n f R ε δ) := by
  have hk : 2*R ≤ f := by exact_mod_cast (show 2*(R:ℝ) ≤ f by linarith)
  let : NeZero a := ⟨by omega⟩
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  let : NeZero d := ⟨by omega⟩
  have k : R ≤ f := by omega
  have t : f < 2*f := by omega
  obtain ⟨K,hK,hg⟩ := fixedDecoder M h (by omega) (by simpa using hf) he hp
  let K' := K.comap (fun p : Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f))) =>
    (p.1.2,p.2)) (by fun_prop)
  refine trialGaussian (restrictPOVM h M) hR hk h he hs hd hu (tailSmall ha hd hu he ht) K' ?_
  intro q y hy
  unfold K'
  rw [paddedDecoder h M t k hR q.1 K y]
  obtain ⟨hρ,htr,_⟩ := plantedStateProperties k t hR q.1
  exact hg _ (zeroPadPositive h hρ) ((zeroPadTrace h _).trans htr)
    (by rw [zeroPadRank,plantedStateRank k t hR]; exact hr) y hy

end
end TrimmedKeyl487
