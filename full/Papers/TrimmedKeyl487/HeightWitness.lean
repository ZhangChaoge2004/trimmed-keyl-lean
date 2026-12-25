import Papers.TrimmedKeyl487.HeightSeparation
import QIT.States.MaximallyMixed

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

theorem heightWitness {k : ℕ} (hk : 9 ≤ k) [NeZero (k^4)] :
    Nonempty (State (Fin (k^4))) ∧
    ∀ ρ : State (Fin (k^4)),
      (heightLaw ρ.pos (k^4) (k^4)).real {z | k^3 < columnHeight (rows z.1)} ≤ heightFailure k := by
  have hp : 0 < k := by omega
  refine ⟨⟨State.maximallyMixed _⟩,fun ρ => ?_⟩
  exact (untrimmedTail ρ.pos ρ.trace_eq_one (k^4) (by positivity : 0 < k^3)).2.2.trans
    (heightFailureBound hk)

end
end TrimmedKeyl487
