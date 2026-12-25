import Papers.TrimmedKeyl487.RSKPolynomialEval

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskCoefficient (t u : RSKImage a)
    (hc : rskCost d (rskExponent u 1) ≤ rskCost d (rskExponent t 1)) :
    (rskPolynomial u).coeff (rskExponent t 1) = if u = t then 1 else 0 := by
  rw [rskPolynomial,MvPolynomial.coeff_sum,Finset.sum_eq_single (1 : RSKPerms a)]
  · rw [MvPolynomial.coeff_monomial,rskSignOne]
    exact if_congr (rskDiagonalInjective a).eq_iff rfl rfl
  · intro σ _ hs
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    exact fun he => hs (rskUniqueExponent hc he).1
  · simp

end TrimmedKeyl487
