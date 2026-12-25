import Papers.TrimmedKeyl487.SeparatedEvents

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {d f n r a : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {δ ε : ℝ}

theorem informationTrial (M : GeneralPOVM Y (Word (2*f) n)) (hr : 0 < r)
    (hk : 2*r ≤ f) (h : 2*f ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hd : 0 < δ) (hu : δ ≤ 1/3)
    (htail : 2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * r * ε^2 / 2) ≤ (1/65536)*δ)
    (K : Kernel (Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f)))) (Fin a → ℝ)) [IsMarkovKernel K]
    (hg : trialGuarantee M (show f < 2*f by omega) (show r ≤ f by omega)
      hr h K ε ((1/65536)*δ)) :
    Real.log (2*a/δ)/128 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  have k : r ≤ f := by omega
  have t : f < 2*f := by omega
  have hc : 0 ≤ (1/65536)*δ := by positivity
  apply thresholdTest M hr hk he hs hd hu K
  · refine le_trans ?_ (separatedHit M t k hr h K he hs hc hg)
    have hh := signalTrialsMass (I := Fin a) k hr h he hs
    rw [Fintype.card_fin] at hh
    linarith only [hh,htail]
  · refine (separatedCross M t k hr h K he hs hc hg).trans ?_
    have hh := excludedMass (I := Fin a) k t h hr he hs
    rw [Fintype.card_fin] at hh
    linarith only [hh,htail]

end
end TrimmedKeyl487
