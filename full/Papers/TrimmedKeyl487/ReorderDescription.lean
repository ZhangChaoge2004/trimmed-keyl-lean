import Papers.TrimmedKeyl487.ColumnEncoding
import Papers.TrimmedKeyl487.LongColumnEvent

namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem reorderDescription (a : Diagram d n) (K : ℕ) :
    let h := heights a
    Fintype.card (ColumnSide h K × Fin n) = n^2 ∧
    (∀ i, ∃! b, columnBits h K (i,b) = true) ∧
    (∀ b, ∃! i, columnBits h K (i,b) = true) ∧
    (∀ (I : FlagIndices h) i, (cutIndex h K I).1 i = I (cutOrder h K (.inl i))) ∧
    (∀ (I : FlagIndices h) j, (cutIndex h K I).2 j = I (cutOrder h K (.inr j))) ∧
    (K < rowCount h ↔ ∃ b, K < (h b).val) := by
  refine ⟨columnBitLength _ _,?_,?_,cutShort _ _,cutLong _ _,longColumnEvent a K⟩
  · intro i
    exact ⟨cutOrder _ _ i,(columnBitRead _ _ _ _).mpr rfl,
      fun b hb => ((columnBitRead _ _ _ _).mp hb).symm⟩
  · intro b
    let e := cutOrder (heights a) K
    exact ⟨e.symm b,(columnBitRead _ _ _ _).mpr (e.apply_symm_apply _),
      fun i hi => e.injective (((columnBitRead _ _ _ _).mp hi).trans (e.apply_symm_apply b).symm)⟩

end
end TrimmedKeyl487
