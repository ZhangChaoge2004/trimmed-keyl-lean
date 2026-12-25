import Papers.TrimmedKeyl487.RSKTimeRows

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskDescending {w : List α} {u : List (α ×ₗ ℕ)} (hu : u <+ rskStandardize w) :
    u.Pairwise (· > ·) ↔ (u.map rskLetter).Pairwise (· > ·) := by
  have ht := (rskStampTime w).sublist hu
  rw [pairwise_map]
  constructor
  · intro he
    exact (ht.and he).imp fun ⟨ha,hb⟩ => (rskLaterLT (fun _ => ha)).mp hb
  · intro he
    exact he.imp fun h => Prod.Lex.lt_iff.mpr (Or.inl h)

theorem rskDescendingLift {w u : List α} (hu : u <+ w) (hd : u.Pairwise (· > ·)) :
    ∃ v, v <+ rskStandardize w ∧ v.map rskLetter = u ∧ v.Pairwise (· > ·) := by
  rw [← rskStampLetters w] at hu
  obtain ⟨v,hv,he⟩ := sublist_map_iff.mp hu
  exact ⟨v,hv,he.symm,(rskDescending hv).mpr (he ▸ hd)⟩

end TrimmedKeyl487
