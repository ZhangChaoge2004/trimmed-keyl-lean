import Papers.TrimmedKeyl487.RSKWordTail

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskCutUnique {a b c d : List α} {y : α}
    (ha : ∀ z ∈ a, z < y) (hb : ∀ z ∈ b, y ≤ z)
    (hc : ∀ z ∈ c, z < y) (hd : ∀ z ∈ d, y ≤ z)
    (he : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,he⟩
    | cons z c =>
      change b = z :: (c ++ d) at he
      exact False.elim (not_lt_of_ge (hb z (by rw [he]; simp)) (hc z (by simp)))
  | cons z a ih =>
    cases c with
    | nil =>
      change z :: (a ++ b) = d at he
      exact False.elim (not_lt_of_ge (hd z (by rw [← he]; simp)) (ha z (by simp)))
    | cons u c =>
      obtain ⟨hzu,hac⟩ := List.cons.inj he
      obtain ⟨h1,h2⟩ := ih (forall_mem_cons.mp ha).2 (forall_mem_cons.mp hc).2 hac
      exact ⟨by rw [hzu,h1],h2⟩

theorem rskBumpCut {x y : α} {r : List α} (hr : r.Pairwise (· ≤ ·))
    (h : (rskRow x r).1 = some y) :
    ∃ a b, r = a ++ y :: b ∧ (rskRow x r).2 = (a ++ [x]) ++ b ∧
      (∀ z ∈ a ++ [x], z < y) ∧ (∀ z ∈ b, y ≤ z) := by
  obtain ⟨hxy,a,b,he,ha,hb⟩ := rskRowSome h
  rw [he,pairwise_append,pairwise_cons] at hr
  refine ⟨a,b,he,by simpa using hb,?_,hr.2.1.1⟩
  intro z hz
  rcases mem_append.mp hz with hz | hz
  · exact (ha z hz).trans_lt hxy
  · simpa only [mem_singleton.mp hz] using hxy

end TrimmedKeyl487
