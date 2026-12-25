import Papers.TrimmedKeyl487.SmallBudget
import Papers.TrimmedKeyl487.FidelityEvent

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d] {ε δ : ℝ}

theorem fidelityCost (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) (hn : 1 ≤ N) (hc : 768 * (Real.log (2*M/δ)/ε^2) ≤ N)
    (ρ : State (Fin d)) (ψ : Fin M → PureVector (Fin d)) :
    MeasurableSet (fidelityEvent (N:=N) ρ ψ ε) ∧
    1-δ ≤ (recordLaw ρ.pos N).real (fidelityEvent ρ ψ ε) ∧
    1-δ ≤ ((trimmedPOVM d N).effect (fidelityEvent ρ ψ ε) * QIT.TensorPower.tensorPowMatrix ρ.matrix N).trace.re := by
  have hf := targetFRange d
  have hb := smallBudgetRate hm he he' hd hd' hf.1 hf.2.le d
  have hv := pureTargetList ψ
  rw [fidelityEventEq ρ ψ ε hn]
  exact protocolAccuracy ρ.pos hn hm ρ.trace_eq_one ρ.matrix.rank_le_width _
    (fun i => (hv i).1) (fun i => (hv i).2.1) (fun i => (hv i).2.2)
    he he' hd hd' hf.1 (by linarith)

end
end TrimmedKeyl487
