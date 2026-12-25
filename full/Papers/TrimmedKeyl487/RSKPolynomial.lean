import Papers.TrimmedKeyl487.RSKDetExpansion

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

abbrev RSKPolynomial (d : ℕ) := MvPolynomial (Fin d × Fin d) ℂ

noncomputable def rskPolynomial (t : RSKImage a) : RSKPolynomial d :=
  ∑ σ : RSKPerms a, monomial (rskExponent t σ) (rskSign σ)

theorem rskMonomialTerm (t : RSKImage a) (σ : RSKPerms a) :
    (monomial (rskExponent t σ) (rskSign σ) : RSKPolynomial d) =
      C (rskSign σ) * ∏ b, ∏ j, X (rskLetterPair t σ b j) := by
  rw [rskExponent,monomial_sum_index]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [monomial_sum_one]
  rfl

end TrimmedKeyl487
