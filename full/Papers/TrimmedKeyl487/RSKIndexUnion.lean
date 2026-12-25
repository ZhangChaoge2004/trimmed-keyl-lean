import Papers.TrimmedKeyl487.RSKUnionBound

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

def rskIndexEvent (c : Composition ℓ) (w : Fin n → Fin d) : Prop :=
  ∃ S : RSKIndexSets n c, rskPositions w S.val

theorem rskIndexUnion (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n : ℕ) (c : Composition ℓ) :
    rskProb p (fun w : Fin n → Fin d => rskIndexEvent c w) ≤
      (Fintype.card (RSKIndexSets n c) : ℝ) * ∏ i, 1 / ((c.blocksFun i).factorial : ℝ) := by
  refine (rskUnionBound p hp _ (fun S : RSKIndexSets n c => fun w => rskPositions w S.val)
    (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _ : RSKIndexSets n c, ∏ i, 1 / ((c.blocksFun i).factorial : ℝ) :=
      Finset.sum_le_sum fun S _ => rskPositionsProb p hp hn S
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end TrimmedKeyl487
