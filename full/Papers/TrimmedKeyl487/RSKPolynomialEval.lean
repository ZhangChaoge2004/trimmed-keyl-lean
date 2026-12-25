import Papers.TrimmedKeyl487.RSKPolynomial

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskPolynomialEval (t : RSKImage a) (f : Fin d × Fin d → ℂ) :
    eval f (rskPolynomial t) =
      flagAmplitude (heights a) (Matrix.of (fun i j => f (i,j))) (rskFlagIndex t) := by
  rw [rskPolynomial,map_sum,rskDetExpansion]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [rskMonomialTerm,map_mul,eval_C,map_prod,eval_X,Matrix.of_apply]

end TrimmedKeyl487
