import Papers.TrimmedKeyl487.KnownObservable
import Papers.TrimmedKeyl487.LocalSample
import Papers.TrimmedKeyl487.LocalList
import Papers.TrimmedKeyl487.SmallBudget

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

variable {d N : ℕ} {A : CMatrix (Fin d)} {ε δ : ℝ}

theorem knownObservableAccuracy (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (ρ : State (Fin d))
    (hn : 0 < N) (he : 0 < ε) (hd : 0 < δ)
    (hc : 2*(Real.log (2/δ)/ε^2) ≤ N) :
    1-δ ≤ (localLaw (finiteCopies (knownObservablePOVM ha hb) N) (ρ.tensorPower N)).real
      {z | |localAverage outcomeSign z - (ρ.matrix*A).trace.re| ≤ ε} := by
  rw [localSample]
  have h := localList (localLaw (knownObservablePOVM ha hb) ρ) (fun _ : Fin 1 => outcomeSign)
    (fun _ => measurable_of_finite _) (fun _ b => (outcomeAbs b).le)
    hn le_rfl he hd (by simpa only [Nat.cast_one,mul_one] using hc)
  simpa [knownObservableMean] using h

theorem knownObservableCost (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 4*(Real.log (2/δ)/ε^2) ∧
      ∀ (d : ℕ) [NeZero d] (A : CMatrix (Fin d)) (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1)
        (ρ : State (Fin d)),
      1-δ ≤ (localLaw (finiteCopies (knownObservablePOVM ha hb) N) (ρ.tensorPower N)).real
        {z | |localAverage outcomeSign z - (ρ.matrix*A).trace.re| ≤ ε} := by
  have hp := precisionHalf (M:=1) le_rfl he he' hd hd'
  rw [Nat.cast_one,mul_one] at hp
  have hu : 0 < 2 * (Real.log (2/δ)/ε^2) := by linarith
  refine ⟨_,Nat.ceil_pos.mpr hu,by linarith [Nat.ceil_lt_add_one hu.le],?_⟩
  intro d _ A ha hb ρ
  exact knownObservableAccuracy ha hb ρ (Nat.ceil_pos.mpr hu) he hd (Nat.le_ceil _)

end
end TrimmedKeyl487
