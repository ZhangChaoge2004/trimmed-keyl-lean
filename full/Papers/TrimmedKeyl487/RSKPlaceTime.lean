import Papers.TrimmedKeyl487.RSKForgetInsert

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskPlaceTime {x y : α ×ₗ ℕ} {p q : List (α ×ₗ ℕ)}
    (hx : rskLetter x < rskLetter y) (hp : ∀ a ∈ p, a ≤ x) (hq : ∀ b ∈ q, y ≤ b)
    (hr : (p ++ y :: q).Pairwise rskEarlier) (hl : ∀ a ∈ p, rskEarlier a x) :
    (y :: (p ++ x :: q)).Pairwise rskEarlier := by
  rw [pairwise_append,pairwise_cons] at hr
  rw [pairwise_cons,pairwise_append,pairwise_cons]
  have hpy (a : α ×ₗ ℕ) (ha : a ∈ p) : rskEarlier y a := by
    have h : rskLetter a ≤ rskLetter x := Prod.Lex.monotone_fst_ofLex (hp a ha)
    exact fun e => ((lt_of_le_of_lt h hx).ne e.symm).elim
  have hxq (b : α ×ₗ ℕ) (hb : b ∈ q) : rskEarlier x b := by
    have h : rskLetter y ≤ rskLetter b := Prod.Lex.monotone_fst_ofLex (hq b hb)
    exact fun e => ((lt_of_lt_of_le hx h).ne e).elim
  refine ⟨?_,hr.1,⟨hxq,hr.2.1.2⟩,?_⟩
  · intro a ha
    rcases mem_append.mp ha with h | h
    · exact hpy a h
    · rcases mem_cons.mp h with rfl | h
      · exact fun e => (hx.ne e.symm).elim
      · exact hr.2.1.1 a h
  · exact fun a ha => forall_mem_cons.mpr ⟨hl a ha,fun b hb =>
      hr.2.2 a ha b (mem_cons_of_mem _ hb)⟩

end TrimmedKeyl487
