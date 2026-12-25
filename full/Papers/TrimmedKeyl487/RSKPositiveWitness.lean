import Papers.TrimmedKeyl487.RSKStrip

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskPositiveWitness (K : ℕ) (hp : 0 < loss (rskDiagram w) K) :
    ∃ b : ℕ, 0 < b ∧ b ≤ rskLongCount w K ∧ b * (K+1) ≤ loss (rskDiagram w) K ∧
      ∃ T : Fin b → Finset (Fin n), rskPositions w T ∧
        (∀ i, 0 < (T i).card) ∧ rskSize T = loss (rskDiagram w) K := by
  obtain ⟨S,hs,_,he,_⟩ := rskDiscardWitness w K
  obtain ⟨b,hb,T,ht,hn,hf⟩ := rskStrip hs
  have hc := hf.trans he
  have hpos : 0 < b := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    subst b
    simp [rskSize] at hc
    omega
  exact ⟨b,hpos,hb,(Nat.mul_le_mul_right _ hb).trans (rskLongLower w K),T,ht,
    fun i => Finset.card_pos.mpr (hn i),hc⟩

end TrimmedKeyl487
