import Papers.TrimmedKeyl487.RSKSlide

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskInsertKnuth (x : α) {t : List (List α)} (ho : rskOrdered t) :
    RSKKnuth (rskWord t ++ [x]) (rskWord (rskInsert x t)) := by
  induction t generalizing x with
  | nil => exact .refl _
  | cons r t ih =>
    obtain ⟨hr,ht⟩ := forall_mem_cons.mp ho
    rw [rskWord,append_assoc,rskInsert,rskWord]
    refine (RSKKnuth.left (rskWord t) (rskRowKnuth x hr)).trans ?_
    cases hy : (rskRow x r).1 with
    | none => exact .refl _
    | some y =>
      rw [← append_assoc]
      exact RSKKnuth.right _ (ih y ht)

theorem rskTableKnuth (w : List α) : RSKKnuth w (rskWord (rskTable w)) := by
  induction w using rskInduct with
  | hn => exact .refl _
  | hs w x ih =>
    rw [rskSnoc]
    exact (RSKKnuth.right [x] ih).trans (rskInsertKnuth x (rskTableOrder w))

end TrimmedKeyl487
