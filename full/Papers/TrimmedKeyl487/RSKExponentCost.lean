import Papers.TrimmedKeyl487.RSKRearrange
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskCost (d : ℕ) : RSKExponent d →ₗ[ℕ] ℕ :=
  Finsupp.linearCombination ℕ (fun z : Fin d × Fin d => z.2.val * z.1.val)

theorem rskExponentCost (t : RSKImage a) (σ : RSKPerms a) :
    rskCost d (rskExponent t σ) = ∑ b, ∑ j, j.val * (rskFlagIndex t b (σ b j)).val := by
  simp only [rskCost,rskExponent,map_sum,Finsupp.linearCombination_single,one_smul,rskLetterPair,
    Fin.val_castLE]

theorem rskCostBound (t : RSKImage a) (σ : RSKPerms a) :
    rskCost d (rskExponent t σ) ≤ rskCost d (rskExponent t 1) := by
  rw [rskExponentCost,rskExponentCost]
  exact Finset.sum_le_sum fun b _ => rskRearrange (rskFlagStrict t b) (σ b)

end TrimmedKeyl487
