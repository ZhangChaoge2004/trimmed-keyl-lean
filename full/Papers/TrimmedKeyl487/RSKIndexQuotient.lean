import Papers.TrimmedKeyl487.RSKIndexCount
import Mathlib.Basic.Real.Basic

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

theorem rskIndexQuotient (n : ℕ) (c : Composition ℓ) :
    (Fintype.card (RSKIndexSets n c) : ℝ) =
      (n.descFactorial ℓ : ℝ) / ∏ i, ((c.blocksFun i).factorial : ℝ) := by
  apply (eq_div_iff (ne_of_gt (Finset.prod_pos fun i _ =>
    Nat.cast_pos.mpr (Nat.factorial_pos (c.blocksFun i))))).mpr
  exact_mod_cast rskIndexProduct n c

end TrimmedKeyl487
