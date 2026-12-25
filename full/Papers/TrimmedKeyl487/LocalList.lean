import Papers.TrimmedKeyl487.LocalDeviation

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {N M : ℕ} {ε δ : ℝ}

theorem localErrorBudget (hm : 1 ≤ M) (he : 0 < ε) (hd : 0 < δ)
    (hc : 2 * (Real.log (2*M/δ) / ε^2) ≤ N) :
    M * (2 * Real.exp (-(N:ℝ)*ε^2/2)) ≤ δ := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ht : Real.log (2*M/δ) ≤ N*ε^2/2 := by
    have ha : Real.log (2*M/δ)/ε^2 ≤ N/2 := by linarith
    have ha' := (div_le_iff₀ (by positivity : 0 < ε^2)).mp ha
    linarith
  have hh : Real.exp (-(N:ℝ)*ε^2/2) ≤ δ/(2*M) := by
    calc
      _ ≤ Real.exp (-Real.log (2*M/δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  rw [← mul_assoc,mul_comm (M:ℝ),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hh

theorem localList (μ : Measure Y) [IsProbabilityMeasure μ] (X : Fin M → Y → ℝ)
    (hx : ∀ i, Measurable (X i)) (hb : ∀ i y, |X i y| ≤ 1)
    (hn : 0 < N) (hm : 1 ≤ M) (he : 0 < ε) (hd : 0 < δ)
    (hc : 2 * (Real.log (2*M/δ) / ε^2) ≤ N) :
    1-δ ≤ (Measure.pi (fun _ : Fin N => μ)).real
      {z | ∀ i, |localAverage (X i) z - ∫ y, X i y ∂μ| ≤ ε} := by
  let B := fun i => {z : Fin N → Y | ε < |localAverage (X i) z - ∫ y, X i y ∂μ|}
  have hs (i) : MeasurableSet (B i) := by
    unfold B localAverage
    simp only [← Real.norm_eq_abs]
    refine measurableSet_lt measurable_const (Measurable.norm ?_)
    apply Measurable.sub_const
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ (fun j _ => (hx i).comp (measurable_pi_apply j))
  have ht : {z : Fin N → Y | ∀ i, |localAverage (X i) z - ∫ y, X i y ∂μ| ≤ ε} =
      (⋃ i, B i)ᶜ := by ext z; simp [B]
  rw [ht,probReal_compl_eq_one_sub (MeasurableSet.iUnion hs)]
  apply sub_le_sub_left
  refine (measureReal_iUnion_fintype_le B).trans ?_
  refine (Finset.sum_le_sum fun i _ => localDeviation μ (X i) (hx i) (hb i) hn he).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact localErrorBudget hm he hd hc

end
end TrimmedKeyl487
