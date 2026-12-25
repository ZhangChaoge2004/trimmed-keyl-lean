import Papers.TrimmedKeyl487.RSKComposition

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskCompositionWitness (K ℓ : ℕ) (hp : 0 < ℓ) (he : loss (rskDiagram w) K = ℓ) :
    ∃ c : Composition ℓ, 0 < c.length ∧ c.length ≤ rskLongCount w K ∧ c.length * (K+1) ≤ ℓ ∧
      ∃ T : Fin c.length → Finset (Fin n), rskPositions w T ∧
        ∀ i, (T i).card = c.blocksFun i := by
  obtain ⟨b,hb,ha,hk,T,ht,hn,hs⟩ := rskPositiveWitness w K (he.symm ▸ hp)
  obtain ⟨c,hc,hT⟩ := rskToComposition ht hn (hs.trans he)
  exact ⟨c,hc.symm ▸ hb,hc.symm ▸ ha,by rw [hc,← he]; exact hk,hT⟩

end TrimmedKeyl487
