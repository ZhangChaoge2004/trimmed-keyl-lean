import Papers.TrimmedKeyl487.TargetFidelity
import Papers.TrimmedKeyl487.ComplementLaw

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d]

theorem projectionList {A : Fin M → CMatrix (Fin d)} (hp : ∀ i, isPlane k (A i)) :
    validList ((k:ℝ)*(1-k/d)) A ∧
      validList ((k:ℝ)*(1-k/d)) (fun i => 1-A i) ∧
      ∀ i, (1-A i).rank = d-k := by
  refine ⟨fun i => ⟨(hp i).1,projectionNorm (hp i),(projectionCentered (hp i)).le⟩,?_,?_⟩
  · intro i
    have hc := projectionComplement (hp i)
    exact ⟨hc.1,projectionNorm hc,((projectionCentered hc).trans
      (complementBudget (planeRankBound (hp i)))).le⟩
  intro i
  have hc := projectionComplement (hp i)
  exact (projectionPlane hc.1 hc.2.1).mp hc

theorem pureTargetList (ψ : Fin M → PureVector (Fin d)) :
    validList (1-1/(d:ℝ)) (fun i => (ψ i).state.matrix) := by
  simpa only [Nat.cast_one,one_mul] using
    (projectionList (A:=fun i => (ψ i).state.matrix) (fun i => pureTargetPlane (ψ i))).1

end
end TrimmedKeyl487
