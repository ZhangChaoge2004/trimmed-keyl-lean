import Papers.TrimmedKeyl487.RSKProbReindex

namespace TrimmedKeyl487
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem rskLeftMarginal (p : Fin d → ℝ) (hn : ∑ i, p i = 1) (Q : (ι → Fin d) → Prop) :
    rskProb p (fun w : ι ⊕ κ → Fin d => Q (w ∘ Sum.inl)) = rskProb p Q := by
  calc
    _ = ∑ z : (ι → Fin d) × (κ → Fin d),
        (if Q z.1 then rskWeight p z.1 else 0) * rskWeight p z.2 := by
      unfold rskProb
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (Fin d)) _ _ ?_
      intro w
      change (if Q (w ∘ Sum.inl) then rskWeight p w else 0) =
        (if Q (w ∘ Sum.inl) then rskWeight p (w ∘ Sum.inl) else 0) * rskWeight p (w ∘ Sum.inr)
      unfold rskWeight
      rw [Fintype.prod_sum_type]
      split <;> simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,rskWeightTotal p hn,mul_one,rskProb]

end TrimmedKeyl487
