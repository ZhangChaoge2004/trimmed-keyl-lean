import Papers.TrimmedKeyl487.RSKSplit

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskInsert (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | r :: t => (rskRow x r).2 ::
    match (rskRow x r).1 with
    | none => t
    | some y => rskInsert y t

def rskTable (w : List α) : List (List α) := w.foldl (fun t x => rskInsert x t) []

def rskWord {β : Type} : List (List β) → List β
  | [] => []
  | r :: t => rskWord t ++ r

theorem rskSnoc (w : List α) (x : α) : rskTable (w ++ [x]) = rskInsert x (rskTable w) := by
  simp [rskTable,foldl_append]

theorem rskInsertPerm (x : α) (t : List (List α)) :
    (rskWord t ++ [x]).Perm (rskWord (rskInsert x t)) := by
  induction t generalizing x with
  | nil => exact Perm.refl _
  | cons r t ih =>
    rw [rskWord,append_assoc,rskInsert,rskWord]
    refine ((rskRowPerm x r).append_left (rskWord t)).trans ?_
    cases hy : (rskRow x r).1 with
    | none => exact Perm.refl _
    | some y =>
      rw [← append_assoc]
      exact (ih y).append_right _

end TrimmedKeyl487
