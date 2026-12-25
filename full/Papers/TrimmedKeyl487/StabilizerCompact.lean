import Papers.TrimmedKeyl487.StabilizerRead

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stabilizerClosed : IsClosed (rowStabilizer h : Set (FlagUnitary d)) := by
  have he : (rowStabilizer h : Set (FlagUnitary d)) = ⋂ i, ⋂ j,
      ⋂ (_ : TKBounds.rowsOfColumns h i ≠ TKBounds.rowsOfColumns h j),
        {W : FlagUnitary d | W.val i j = 0} := by
    ext W
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_eq ((TKBounds.flagEntryCLM i j).continuous.comp continuous_subtype_val)
    continuous_const

theorem stabilizerCompact [NeZero d] : CompactSpace (rowStabilizer h) := by
  let _ : CompactSpace (FlagUnitary d) := TKBounds.flagUnitaryCompact d
  exact isCompact_iff_compactSpace.mp (stabilizerClosed h).isCompact

end
end TrimmedKeyl487
