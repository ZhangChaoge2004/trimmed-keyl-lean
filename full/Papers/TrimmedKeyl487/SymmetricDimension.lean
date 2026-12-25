import Papers.TrimmedKeyl487.LowProfiles

open QIT
namespace TrimmedKeyl487
noncomputable section

theorem sumSymmetricDimensions (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (h : ℕ) :
    (∑ j ∈ Finset.range (h+1), Module.finrank ℂ (symmetricSubmodule (a := α) j)) =
      (Fintype.card α + h).choose h := by
  induction h with
  | zero => simp [symmetricSubmodule_finrank_eq_choose]
  | succ h ih =>
    rw [Finset.sum_range_succ,ih,symmetricSubmodule_finrank_eq_choose,
      Nat.add_succ (Fintype.card α), Nat.choose_succ_succ]
    congr 2
    omega

end
end TrimmedKeyl487
