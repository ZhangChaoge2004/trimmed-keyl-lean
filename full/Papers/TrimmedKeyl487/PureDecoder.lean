import Papers.TrimmedKeyl487.RowDecoder

open QIT Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

theorem pureDecoderNotPositive (hd : 1 < d) (hn : 0 < n) (ψ : PureVector (Fin d)) :
    IsProbabilityMeasure (recordLaw ψ.state.pos n) ∧
      ∀ᵐ z ∂recordLaw ψ.state.pos n, ¬ (decoder z).PosSemidef := by
  refine ⟨recordProbability _ n ψ.state.trace_eq_one,?_⟩
  rw [rowRecordLaw hn ψ.state.pos ψ.state_matrix_rank_le_one]
  have h := measurableEmbedding_prodMk_left (β:=FlagUnitary d) (rowLabel d n)
  filter_upwards [ae_map_mem_range h.measurableSet_range
    (h.measurable.aemeasurable (μ:=rowFlagLaw n ψ.state.matrix))] with z hz
  obtain ⟨U,rfl⟩ := hz
  exact rowDecoderNotPositive hd hn U

end
end TrimmedKeyl487
