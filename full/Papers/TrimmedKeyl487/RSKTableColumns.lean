import Papers.TrimmedKeyl487.RSKBumpCover

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskColumns : List (List α) → Prop
  | [] => True
  | r :: t => r ≠ [] ∧ rskCover r (t.headD []) ∧ rskColumns t

theorem rskInsertHead (x : α) (t : List (List α)) :
    (rskInsert x t).headD [] = (rskRow x (t.headD [])).2 := by
  cases t <;> rfl

theorem rskInsertColumns (x : α) {t : List (List α)} (ht : rskColumns t) :
    rskColumns (rskInsert x t) := by
  induction t generalizing x with
  | nil => exact ⟨by simp,trivial,trivial⟩
  | cons r t ih =>
    rw [rskColumns] at ht
    rw [rskInsert,rskColumns]
    refine ⟨rskRowNonempty x r,?_⟩
    cases hy : (rskRow x r).1 with
    | none => exact ⟨rskRowCover x ht.2.1,ht.2.2⟩
    | some y =>
      refine ⟨?_,ih y ht.2.2⟩
      rw [rskInsertHead]
      exact rskBumpCover ht.2.1 hy

theorem rskTableColumns (w : List α) : rskColumns (rskTable w) := by
  induction w using rskInduct with
  | hn => trivial
  | hs w x ih => rw [rskSnoc]; exact rskInsertColumns x ih

end TrimmedKeyl487
