import Papers.TrimmedKeyl487.RSKJointMaximum
import Mathlib.Data.Fintype.BigOperators

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskHeightSorted {β : Type} (t : List (List β)) : Antitone (rskHeight t) := by
  intro i j hij
  induction t with
  | nil => exact le_rfl
  | cons r t ih =>
    rw [rskHeightCons,rskHeightCons]
    split <;> split <;> omega

theorem rskHeightBound (j : ℕ) : rskHeight (rskTable (ofFn w)) j ≤ d := by
  refine (rskHeightSorted _ (Nat.zero_le j)).trans ?_
  obtain ⟨S,hs,he⟩ := rskChainsAttain 1 w
  rw [rskSize,Fintype.sum_unique,Finset.sum_range_one] at he
  have hi : Set.InjOn w (↑(S default)) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h|h|h
    · exact ((hs.2 _ _ ha _ hb h).ne hab.symm).elim
    · exact h
    · exact ((hs.2 _ _ hb _ ha h).ne hab).elim
  rw [← he,← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

end TrimmedKeyl487
