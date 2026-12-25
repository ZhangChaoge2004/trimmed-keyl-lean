import Papers.TrimmedKeyl487.RoundDecoder

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem flagBallOpen (V : FlagUnitary d) (r : ℝ) :
    IsOpen {U : FlagUnitary d | ‖U.val-V.val‖ < r} :=
  isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const

theorem flagCover (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (FlagUnitary d), ∀ U : FlagUnitary d,
      ∃ V ∈ s, ‖U.val-V.val‖ < r := by
  let B := fun V : FlagUnitary d => {U : FlagUnitary d | ‖U.val-V.val‖ < r}
  have hb : (univ : Set (FlagUnitary d)) ⊆ ⋃ V, B V := by
    intro U _
    exact mem_iUnion.mpr ⟨U,by simpa [B] using hr⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B (fun V => flagBallOpen V r) hb
  refine ⟨s,fun U => ?_⟩
  obtain ⟨V,hv⟩ := mem_iUnion.mp (hs (mem_univ U))
  obtain ⟨hvs,hlt⟩ := mem_iUnion.mp hv
  exact ⟨V,hvs,hlt⟩

end
end TrimmedKeyl487
