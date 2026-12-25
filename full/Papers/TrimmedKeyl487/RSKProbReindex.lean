import Papers.TrimmedKeyl487.RSKDescendingProb
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set

namespace TrimmedKeyl487
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem rskProbReindex (p : Fin d → ℝ) (e : ι ≃ κ) (Q : (ι → Fin d) → Prop) :
    rskProb p (fun w : κ → Fin d => Q (w ∘ e)) = rskProb p Q := by
  unfold rskProb
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin d))) _ _ ?_
  intro w
  have he : rskWeight p (w ∘ e) = rskWeight p w := e.prod_comp (fun i => p (w i))
  change (if Q (w ∘ e) then rskWeight p w else 0) =
    if Q (w ∘ e) then rskWeight p (w ∘ e) else 0
  rw [he]

end TrimmedKeyl487
