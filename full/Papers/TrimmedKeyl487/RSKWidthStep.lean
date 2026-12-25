import Papers.TrimmedKeyl487.RSKDiagramWidth

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskWidthStep (x : α) (t : List (List α)) (i : ℕ) :
    rskWidth (rskInsert x t) i = (if i = rskDepth x t then 1 else 0) + rskWidth t i := by
  induction t generalizing x i with
  | nil => cases i <;> simp [rskInsert,rskWidth,rskDepth]
  | cons r t ih =>
    rw [rskInsert,rskDepth]
    cases ho : (rskRow x r).1 with
    | none =>
      cases i <;> simp [rskWidth,(rskRowNone ho).2,add_comm]
    | some y =>
      obtain ⟨_,a,b,hr,_,he⟩ := rskRowSome ho
      have hl : (rskRow x r).2.length = r.length := by rw [he,hr]; simp
      cases i with
      | zero => simp [rskWidth,hl]
      | succ i => simpa only [rskWidth,Nat.succ.injEq] using ih y i

end TrimmedKeyl487
