import Papers.TrimmedKeyl487.RSKKnuth

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskMoveLeft {x y : α} {p : List α} (hxy : x < y)
    (ho : p.Pairwise (· ≤ ·)) (hp : ∀ a ∈ p, a ≤ x) :
    RSKKnuth (p ++ [y,x]) (y :: (p ++ [x])) := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := forall_mem_cons.mp hp
    obtain ⟨ho,hs⟩ := pairwise_cons.mp ho
    refine (RSKKnuth.left [a] (ih hs hp)).trans ?_
    cases p with
    | nil => exact .one ha hxy
    | cons b p =>
      exact RSKKnuth.right (p ++ [x]) (.one (ho b (by simp))
        (lt_of_le_of_lt (hp b (by simp)) hxy))

theorem rskRowKnuth (x : α) {r : List α} (hr : r.Pairwise (· ≤ ·)) :
    RSKKnuth (r ++ [x]) ((rskRow x r).1.toList ++ (rskRow x r).2) := by
  cases hy : (rskRow x r).1 with
  | none => rw [(rskRowNone hy).2]; exact .refl _
  | some y =>
    obtain ⟨hx,p,q,he,hp,hq⟩ := rskRowSome hy
    rw [he,pairwise_append] at hr
    rw [hq,he,append_assoc]
    refine (RSKKnuth.left p (rskMoveRight hx hr.2.1)).trans ?_
    simpa only [append_assoc,cons_append,nil_append,Option.toList_some] using
      (RSKKnuth.right q (rskMoveLeft hx hr.1 hp))

end TrimmedKeyl487
