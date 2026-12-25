import Papers.TrimmedKeyl487.RSKCoefficient

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskPolynomialIndependent (a : Diagram d n) :
    LinearIndependent ℂ (rskPolynomial (a := a)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf t
  by_contra ht
  let s := Finset.univ.filter (fun u => f u ≠ 0)
  have hs : s.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s (fun u => rskCost d (rskExponent u 1)) hs
  have he := congrArg (fun P : RSKPolynomial d => P.coeff (rskExponent v 1)) hf
  change (∑ u, f u • rskPolynomial u).coeff (rskExponent v 1) =
    (0 : RSKPolynomial d).coeff (rskExponent v 1) at he
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single v] at he
  · rw [MvPolynomial.coeff_smul,rskCoefficient v v le_rfl,ite_eq_left rfl] at he
    exact (Finset.mem_filter.mp hv).2 (by simpa using he)
  · intro u hu hn
    rw [MvPolynomial.coeff_smul]
    by_cases hz : f u = 0
    · rw [hz,zero_smul]
    · rw [rskCoefficient v u (hm u (Finset.mem_filter.mpr ⟨hu,hz⟩)),ite_eq_right hn,smul_zero]
  · simp

end TrimmedKeyl487
