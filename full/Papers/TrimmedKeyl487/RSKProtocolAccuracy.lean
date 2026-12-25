import Papers.TrimmedKeyl487.RecordConfidence
import Papers.TrimmedKeyl487.Protocol

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n M r : ℕ} {ε δ F : ℝ} {ρ : CMatrix (Fin d)} [NeZero d]

theorem rskProtocolAccuracy (hp : ρ.PosSemidef) (hn : 0 < n) (hm : 1 ≤ M) (ht : ρ.trace = 1)
    (hr : ρ.rank ≤ r) (A : Fin M → CMatrix (Fin d))
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1)
    (hf : ∀ i, ((centered (A i))ᴴ * centered (A i)).trace.re ≤ F)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hF : 0 ≤ F)
    (hbudget : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n) :
    MeasurableSet (simultaneous (n:=n) ρ A ε) ∧
    1-δ ≤ (recordLaw hp n).real (simultaneous ρ A ε) ∧
    1-δ ≤ ((trimmedPOVM d n).effect (simultaneous ρ A ε) * tensorPowMatrix ρ n).trace.re := by
  have hs : MeasurableSet (simultaneous (n:=n) ρ A ε) := by
    rw [simultaneousCompl hp hn A ha]
    exact (badListMeasurable _ _ _).compl
  let := recordProbability hp n ht
  have h : 1-δ ≤ (recordLaw hp n).real (simultaneous ρ A ε) := by
    rw [simultaneousCompl hp hn A ha,probReal_compl_eq_one_sub (badListMeasurable _ _ _)]
    exact sub_le_sub_left
      (recordConfidence hp ht hn hr hm A ha hb hf hε hε1 hδ hδ1 hF hbudget) _
  exact ⟨hs,h,h.trans_eq (protocolBornReal hp hs)⟩

end
end TrimmedKeyl487
