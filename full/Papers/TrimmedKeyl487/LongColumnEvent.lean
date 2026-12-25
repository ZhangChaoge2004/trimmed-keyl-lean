import Papers.TrimmedKeyl487.ColumnLoss

namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem lossPositiveIff (a : Diagram d n) (K : ℕ) :
    0 < loss a K ↔ K < columnHeight (rows a) := by
  constructor
  · intro h
    by_contra! he
    exact h.ne' (lossZero a he)
  · intro h
    rw [lossDelete a rfl h]
    omega

theorem longColumnEvent (a : Diagram d n) (K : ℕ) :
    K < rowCount (heights a) ↔ ∃ b, K < (heights a b).val := by
  constructor
  · intro h
    by_contra! hl
    exact h.not_ge (rowCountBound _ hl)
  · rintro ⟨b,hb⟩
    have hv : 0 < rowAt (heights a) K :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
    have hp : 0 < loss a K :=
      (Nat.mul_pos hv (Nat.succ_pos K)).trans_le (discardedLower _ (heightsSorted a) K)
    have he : rowCount (heights a) = columnHeight (rows a) := by
      unfold rowCount
      rw [heightsRows]
      rfl
    rw [he]
    exact (lossPositiveIff a K).mp hp

end
end TrimmedKeyl487
