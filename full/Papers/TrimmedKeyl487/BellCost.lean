import Papers.TrimmedKeyl487.BellSuccess
import Papers.TrimmedKeyl487.SmallBudget

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {N M : ℕ} {ε δ : ℝ}
open QIT

theorem bellCost (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 4 * (Real.log (2*M/δ)/ε^2) ∧
      ∀ (n : ℕ) (ρ : State (BellIndex n)) (u : Fin M → Fin n → Bool),
        MeasurableSet (bellSuccessSet (N:=N) ρ u ε) ∧
        1-δ ≤ (localLaw (finiteCopies (bellPauli n) N) (ρ.tensorPower N)).real
          (bellSuccessSet ρ u ε) := by
  have hp := precisionHalf hm he he' hd hd'
  have hu : 0 < 2 * (Real.log (2*M/δ)/ε^2) := by linarith
  have hn := Nat.ceil_pos.mpr hu
  refine ⟨_,hn,by linarith [Nat.ceil_lt_add_one hu.le],fun n ρ u => ⟨?_,
    bellSuccess ρ u hn hm he hd (Nat.le_ceil _)⟩⟩
  exact Set.toFinite _ |>.measurableSet

end
end TrimmedKeyl487
