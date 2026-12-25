import Papers.TrimmedKeyl487.RSKBaseBound

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskFixedBound (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n K : ℕ) (c : Composition ℓ) (hl : 0 < ℓ) :
    rskProb p (fun w : Fin n → Fin d => c.length * (K+1) ≤ ℓ ∧ rskIndexEvent c w) ≤
      (rskTailBase n K)^ℓ := by
  by_cases hk : c.length * (K+1) ≤ ℓ
  · simp only [hk,true_and]
    exact (rskFactorialUnion p hp hn n c).trans ((rskFactorialBound n c).trans
      ((rskMeanRatio n c hl).trans (rskBaseBound n K c hl hk)))
  · simp only [hk,false_and,rskProb,↓reduceIte,Finset.sum_const_zero]
    exact pow_nonneg (rskTailBaseNonneg n K) _

theorem rskLayerCovered (w : Fin n → Fin d) (K : ℕ) (hl : 0 < ℓ)
    (he : loss (rskDiagram w) K = ℓ) :
    ∃ c : Composition ℓ, c.length * (K+1) ≤ ℓ ∧ rskIndexEvent c w := by
  obtain ⟨c,_,_,hk,T,ht,hc⟩ := rskCompositionWitness w K ℓ hl he
  exact ⟨c,hk,⟨T,ht.1,hc⟩,ht⟩

end TrimmedKeyl487
