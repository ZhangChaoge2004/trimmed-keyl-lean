import Papers.TrimmedKeyl487.FlagCover

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem flagChoice (s : Finset (FlagUnitary d)) (r : ℝ) :
    ∃ R : FlagUnitary d → FlagUnitary d, Measurable R ∧
      ∀ U : FlagUnitary d, (∃ V ∈ s, ‖U.val-V.val‖ < r) →
        R U ∈ s ∧ ‖U.val-(R U).val‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,measurable_id,by simp⟩
  | @insert V s _ ih =>
    obtain ⟨R,hm,hs⟩ := ih
    let B := {U : FlagUnitary d | ‖U.val-V.val‖ < r}
    refine ⟨B.piecewise (fun _ => V) R,
      measurable_const.piecewise (flagBallOpen V r).measurableSet hm,?_⟩
    intro U hu
    by_cases ht : U ∈ B
    · rw [Set.piecewise_eq_of_mem B _ _ ht]
      exact ⟨Finset.mem_insert_self _ _,ht⟩
    · rw [Set.piecewise_eq_of_notMem B _ _ ht]
      obtain ⟨W,hw,hle⟩ := hu
      have hw' : W ∈ s := (Finset.mem_insert.mp hw).resolve_left (by rintro rfl; exact ht hle)
      obtain ⟨h1,h2⟩ := hs U ⟨W,hw',hle⟩
      exact ⟨Finset.mem_insert_of_mem h1,h2⟩

end
end TrimmedKeyl487
