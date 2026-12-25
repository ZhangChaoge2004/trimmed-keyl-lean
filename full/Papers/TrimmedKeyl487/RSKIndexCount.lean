import Papers.TrimmedKeyl487.RSKLabelEquiv

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

theorem rskSlotsCard (c : Composition ℓ) : Fintype.card (RSKSlots c) = ℓ :=
  (Fintype.card_congr c.blocksFinEquiv).trans (Fintype.card_fin _)

theorem rskIndexProduct (n : ℕ) (c : Composition ℓ) :
    Fintype.card (RSKIndexSets n c) * ∏ i, (c.blocksFun i).factorial = n.descFactorial ℓ := by
  have h := Fintype.card_congr (rskLabelEquiv n c)
  rw [Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,rskSlotsCard] at h
  simp only [rskLabelsCard,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  exact h

theorem rskIndexCount (n : ℕ) (c : Composition ℓ) :
    Fintype.card (RSKIndexSets n c) = n.descFactorial ℓ / ∏ i, (c.blocksFun i).factorial := by
  rw [← rskIndexProduct n c,Nat.mul_div_cancel _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)]

end TrimmedKeyl487
