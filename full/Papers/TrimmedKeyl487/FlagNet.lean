import Papers.TrimmedKeyl487.FlagChoice

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem flagNet (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) :
    ∃ R : FlagUnitary d → FlagUnitary d, Measurable R ∧
      (range R).Finite ∧ ∀ U, ‖U.val-(R U).val‖ ≤ r := by
  obtain ⟨s,hs⟩ := flagCover d hr
  obtain ⟨R,hm,hR⟩ := flagChoice s r
  refine ⟨R,hm,s.finite_toSet.subset ?_,fun U => (hR U (hs U)).2.le⟩
  rintro _ ⟨U,rfl⟩
  exact (hR U (hs U)).1

end
end TrimmedKeyl487
