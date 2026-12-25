import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Prod.Lex

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskRow (x : α) : List α → Option α × List α
  | [] => (none, [x])
  | y :: r =>
    if x < y then (some y, x :: r)
    else ((rskRow x r).1, y :: (rskRow x r).2)

theorem rskRowPerm (x : α) (r : List α) :
    (r ++ [x]).Perm ((rskRow x r).1.toList ++ (rskRow x r).2) := by
  induction r with
  | nil => exact Perm.refl _
  | cons y r ih =>
    by_cases h : x < y
    · rw [rskRow,ite_eq_left h]
      exact perm_append_comm.trans (Perm.swap y x r)
    · rw [rskRow,ite_eq_right h,cons_append]
      exact (ih.cons y).trans perm_middle.symm

end TrimmedKeyl487
