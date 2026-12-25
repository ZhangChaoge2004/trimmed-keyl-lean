import Papers.TrimmedKeyl487.RSKRow

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskRowNone {x : α} {r : List α} (h : (rskRow x r).1 = none) :
    (∀ a ∈ r, a ≤ x) ∧ (rskRow x r).2 = r ++ [x] := by
  induction r with
  | nil => simp [rskRow]
  | cons y r ih =>
    by_cases hy : x < y
    · simp [rskRow,hy] at h
    · rw [rskRow,ite_eq_right hy] at h ⊢
      obtain ⟨ha,hb⟩ := ih h
      exact ⟨forall_mem_cons.mpr ⟨le_of_not_gt hy,ha⟩,congrArg (List.cons y) hb⟩

theorem rskRowSome {x y : α} {r : List α} (h : (rskRow x r).1 = some y) :
    x < y ∧ ∃ p q, r = p ++ y :: q ∧ (∀ a ∈ p, a ≤ x) ∧ (rskRow x r).2 = p ++ x :: q := by
  induction r with
  | nil => simp [rskRow] at h
  | cons a r ih =>
    by_cases ha : x < a
    · simp only [rskRow,ite_eq_left ha,Option.some.injEq] at h
      subst y
      exact ⟨ha,[],r,rfl,by simp,by simp [rskRow,ha]⟩
    · rw [rskRow,ite_eq_right ha] at h ⊢
      obtain ⟨hy,p,q,hr,hp,hq⟩ := ih h
      exact ⟨hy,a :: p,q,congrArg (List.cons a) hr,
        forall_mem_cons.mpr ⟨le_of_not_gt ha,hp⟩,congrArg (List.cons a) hq⟩

end TrimmedKeyl487
