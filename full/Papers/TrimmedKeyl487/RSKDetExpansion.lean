import Papers.TrimmedKeyl487.RSKStrictCost
import Mathlib.Algebra.MvPolynomial.Funext

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskSign (σ : RSKPerms a) : ℂ :=
  ∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : ℂ)

theorem rskSignOne (a : Diagram d n) : rskSign (1 : RSKPerms a) = 1 := by
  simp [rskSign]

theorem rskDetExpansion (t : RSKImage a) (X : CMatrix (Fin d)) :
    flagAmplitude (heights a) X (rskFlagIndex t) =
      ∑ σ : RSKPerms a, rskSign σ * ∏ b, ∏ j,
        X (rskLetterPair t σ b j).1 (rskLetterPair t σ b j).2 := by
  simp only [flagAmplitude,columnMinor,Matrix.det_apply',Matrix.submatrix_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

end TrimmedKeyl487
