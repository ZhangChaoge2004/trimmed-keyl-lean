import Papers.TrimmedKeyl487.RSKFactorialBound

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

noncomputable def rskLogSum (c : Composition ℓ) : ℝ :=
  ∑ i, (c.blocksFun i : ℝ) * log (c.blocksFun i)

theorem rskLogProduct (c : Composition ℓ) :
    exp (rskLogSum c) = ∏ i, (c.blocksFun i : ℝ) ^ c.blocksFun i := by
  rw [rskLogSum,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Real.exp_nat_mul,Real.exp_log (rskBlockPos c i)]

theorem rskBlockProduct (c : Composition ℓ) :
    (∏ i, ((c.blocksFun i : ℝ) / exp 1) ^ (2 * c.blocksFun i)) =
      (exp (rskLogSum c) / exp 1 ^ ℓ)^2 := by
  calc
    _ = ∏ i, (((c.blocksFun i : ℝ) ^ c.blocksFun i) / exp 1 ^ c.blocksFun i)^2 :=
      Finset.prod_congr rfl fun i _ => by rw [mul_comm 2,pow_mul,div_pow]
    _ = _ := by
      rw [Finset.prod_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,c.sum_blocksFun,
        rskLogProduct]

end TrimmedKeyl487
