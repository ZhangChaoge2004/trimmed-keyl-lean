import Papers.TrimmedKeyl487.RSKPositionsProb

namespace TrimmedKeyl487
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rskUnionBound {α : Type} [Fintype α] (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (P : (ι → Fin d) → Prop) (Q : α → (ι → Fin d) → Prop)
    (h : ∀ w, P w → ∃ a, Q a w) :
    rskProb p P ≤ ∑ a, rskProb p (Q a) := by
  unfold rskProb
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  refine Finset.sum_le_sum fun w _ => ?_
  have h0 (a : α) (_ : a ∈ Finset.univ) : 0 ≤ if Q a w then rskWeight p w else 0 := by
    split
    · exact rskWeightNonneg p hp w
    · exact le_rfl
  by_cases hw : P w
  · obtain ⟨a,ha⟩ := h w hw
    simpa only [hw,ha,↓reduceIte] using
      (Finset.single_le_sum h0 (Finset.mem_univ a))
  · rw [ite_eq_right hw]
    exact Finset.sum_nonneg h0

end TrimmedKeyl487
