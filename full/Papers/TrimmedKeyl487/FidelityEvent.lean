import Papers.TrimmedKeyl487.ProjectorLists
import Papers.TrimmedKeyl487.CommonTarget

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d]

def fidelityEvent (ρ : State (Fin d)) (ψ : Fin M → PureVector (Fin d)) (ε : ℝ) :
    Set (Outcome d N) :=
  {z | ∀ i, |(decoder z * (ψ i).state.matrix).trace.re - ρ.squaredFidelity (ψ i).state| ≤ ε}

theorem fidelityEventEq (ρ : State (Fin d)) (ψ : Fin M → PureVector (Fin d)) (ε : ℝ)
    (hn : 1 ≤ N) :
    fidelityEvent (N:=N) ρ ψ ε = simultaneous ρ.matrix (fun i => (ψ i).state.matrix) ε := by
  rw [← sameTarget ρ.pos hn _ (pureTargetList ψ) ε]
  ext z
  simp only [fidelityEvent,Set.mem_ofPred_eq,Set.mem_preimage,recordEstimates,closeEstimates,
    fun i => (pureTargetRead ρ (ψ i)).1]

end
end TrimmedKeyl487
