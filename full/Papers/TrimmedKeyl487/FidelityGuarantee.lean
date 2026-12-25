import Papers.TrimmedKeyl487.FidelityCost

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d] {ε δ : ℝ}

theorem fidelityGuarantee (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 770 * (Real.log (2*M/δ)/ε^2) ∧
      ∀ (ρ : State (Fin d)) (ψ : Fin M → PureVector (Fin d)),
        MeasurableSet (fidelityEvent (N:=N) ρ ψ ε) ∧
        1-δ ≤ (recordLaw ρ.pos N).real (fidelityEvent ρ ψ ε) ∧
        1-δ ≤ ((trimmedPOVM d N).effect (fidelityEvent ρ ψ ε) * QIT.TensorPower.tensorPowMatrix ρ.matrix N).trace.re := by
  have hp := precisionHalf hm he he' hd hd'
  have hu : 0 < 768 * (Real.log (2*M/δ)/ε^2) := by linarith
  have hn := Nat.ceil_pos.mpr hu
  exact ⟨_,hn,by linarith [Nat.ceil_lt_add_one hu.le],fidelityCost hm he he' hd hd' hn (Nat.le_ceil _)⟩

end
end TrimmedKeyl487
