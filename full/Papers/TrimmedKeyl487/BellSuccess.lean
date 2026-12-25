import Papers.TrimmedKeyl487.LocalList
import Papers.TrimmedKeyl487.BellMean

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {N M : ℕ} {ε δ : ℝ}
open QIT
variable {n : ℕ}

def bellSuccessSet (ρ : State (BellIndex n)) (u : Fin M → Fin n → Bool) (ε : ℝ) :
    Set (Fin N → BellRecord n) := {z | ∀ i,
  |localAverage (bellValue (u i)) z - ρ.squaredFidelity (bellFamily (u i)).state| ≤ ε}

theorem bellSuccess (ρ : State (BellIndex n)) (u : Fin M → Fin n → Bool)
    (hn : 0 < N) (hm : 1 ≤ M) (he : 0 < ε) (hd : 0 < δ)
    (hc : 2 * (Real.log (2*M/δ)/ε^2) ≤ N) :
    1-δ ≤ (localLaw (finiteCopies (bellPauli n) N) (ρ.tensorPower N)).real
      (bellSuccessSet ρ u ε) := by
  rw [localSample]
  have h := localList (localLaw (bellPauli n) ρ) (fun i => bellValue (u i))
    (fun _ => measurable_of_finite _) (fun _ _ => (bellValueAbs _ _).le) hn hm he hd hc
  simpa only [bellMean,bellSuccessSet] using h

end
end TrimmedKeyl487
