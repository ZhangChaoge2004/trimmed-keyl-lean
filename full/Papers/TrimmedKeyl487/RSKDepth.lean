import Papers.TrimmedKeyl487.RSKRowRestore

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskDepth (x : α) : List (List α) → ℕ
  | [] => 0
  | r :: t =>
    match (rskRow x r).1 with
    | none => 0
    | some y => rskDepth y t + 1

theorem rskRestoreNil {x z : α} {t : List (List α)} (ht : rskColumns t)
    (hd : rskDepth z t = 0) (he : rskInsert z t = [[x]]) : z = x ∧ t = [] := by
  cases t with
  | nil =>
    rw [rskInsert] at he
    exact ⟨(List.cons.inj (List.cons.inj he).1).1,rfl⟩
  | cons r t =>
    rw [rskInsert] at he
    rw [rskDepth] at hd
    cases h : (rskRow z r).1 with
    | none =>
      have hl := (List.cons.inj he).1
      rw [(rskRowNone h).2] at hl
      have hr := (List.append_inj' (show r ++ [z] = [] ++ [x] from hl) rfl).1
      exact False.elim ((show r ≠ [] from (show rskColumns (r :: t) from ht).1) hr)
    | some y => simp [h] at hd

end TrimmedKeyl487
