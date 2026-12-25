import Papers.TrimmedKeyl487.RSKDescendingSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TrimmedKeyl487
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def rskWeight (p : Fin d → ℝ) (w : ι → Fin d) : ℝ := ∏ i, p (w i)

noncomputable def rskProb (p : Fin d → ℝ) (Q : (ι → Fin d) → Prop) : ℝ :=
  ∑ w, if Q w then rskWeight p w else 0

omit [DecidableEq ι] in
theorem rskWeightNonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (w : ι → Fin d) :
    0 ≤ rskWeight p w := Finset.prod_nonneg fun _ _ => hp _

theorem rskWeightTotal (p : Fin d → ℝ) (hn : ∑ i, p i = 1) :
    (∑ w : ι → Fin d, rskWeight p w) = 1 := by
  unfold rskWeight
  rw [← Fintype.prod_sum]
  simp [hn]

theorem rskProbNonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (Q : (ι → Fin d) → Prop) :
    0 ≤ rskProb p Q := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact rskWeightNonneg p hp w
  · exact le_rfl

theorem rskProbBound (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (Q : (ι → Fin d) → Prop) : rskProb p Q ≤ 1 := by
  refine le_trans ?_ (rskWeightTotal (ι := ι) p hn).le
  apply Finset.sum_le_sum
  intro w _
  split
  · exact le_rfl
  · exact rskWeightNonneg p hp w

end TrimmedKeyl487
