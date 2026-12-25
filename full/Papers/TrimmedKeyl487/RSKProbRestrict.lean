import Papers.TrimmedKeyl487.RSKLeftMarginal

namespace TrimmedKeyl487
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

noncomputable def rskCompleteEmbedding (e : ι ↪ κ) : ι ⊕ ↥(Set.range e)ᶜ ≃ κ :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range e))

omit [DecidableEq ι] [Fintype κ] in
theorem rskCompleteEmbeddingLeft (e : ι ↪ κ) (i : ι) :
    rskCompleteEmbedding e (.inl i) = e i := rfl

theorem rskProbRestrict (p : Fin d → ℝ) (hn : ∑ i, p i = 1) (e : ι ↪ κ)
    (Q : (ι → Fin d) → Prop) :
    rskProb p (fun w : κ → Fin d => Q (w ∘ e)) = rskProb p Q := by
  exact (rskProbReindex p (rskCompleteEmbedding e)
    (fun w => Q (w ∘ Sum.inl))).trans (rskLeftMarginal p hn Q)

end TrimmedKeyl487
