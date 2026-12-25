import Papers.TrimmedKeyl487.RSKFixedBound

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskLayerProb (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n K ℓ : ℕ) (hl : 0 < ℓ) :
    rskProb p (fun w : Fin n → Fin d => loss (rskDiagram w) K = ℓ) ≤
      (2 : ℝ)^(ℓ-1) * (rskTailBase n K)^ℓ := by
  refine (rskUnionBound p hp _
    (fun c : Composition ℓ => fun w : Fin n → Fin d =>
      c.length * (K+1) ≤ ℓ ∧ rskIndexEvent c w) (fun w he => rskLayerCovered w K hl he)).trans ?_
  calc
    _ ≤ ∑ _ : Composition ℓ, (rskTailBase n K)^ℓ :=
      Finset.sum_le_sum fun c _ => rskFixedBound p hp hn n K c hl
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,rskCompositionCount,nsmul_eq_mul]
      norm_cast

end TrimmedKeyl487
