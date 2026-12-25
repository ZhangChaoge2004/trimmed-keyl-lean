import Papers.TrimmedKeyl487.RSKIndexUnion

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

noncomputable def rskFactorialRatio (n : ℕ) (c : Composition ℓ) : ℝ :=
  (n.descFactorial ℓ : ℝ) / ∏ i, ((c.blocksFun i).factorial : ℝ)^2

theorem rskFactorialUnion (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n : ℕ) (c : Composition ℓ) :
    rskProb p (fun w : Fin n → Fin d => rskIndexEvent c w) ≤ rskFactorialRatio n c := by
  refine (rskIndexUnion p hp hn n c).trans_eq ?_
  rw [rskIndexQuotient,Finset.prod_div_distrib,Finset.prod_const_one,div_mul_div_comm,
    mul_one,rskFactorialRatio,Finset.prod_pow, sq]

end TrimmedKeyl487
