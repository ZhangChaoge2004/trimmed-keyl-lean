import Papers.TrimmedKeyl487.RSKPlaceTime

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskRowTime {x : α ×ₗ ℕ} {r : List (α ×ₗ ℕ)}
    (ho : r.Pairwise (· ≤ ·)) (ht : (r ++ [x]).Pairwise rskEarlier) :
    ((rskRow x r).1.toList ++ (rskRow x r).2).Pairwise rskEarlier := by
  cases hy : (rskRow x r).1 with
  | none =>
    rw [(rskRowNone hy).2]
    exact ht
  | some y =>
    obtain ⟨hx,p,q,he,hp,hq⟩ := rskRowSome hy
    rw [he,pairwise_append,pairwise_cons] at ho
    rw [he,pairwise_append] at ht
    have hl : rskEarlier y x := ht.2.2 y (by simp) x (by simp)
    rw [hq]
    exact rskPlaceTime ((rskLaterLT hl).mp hx) hp ho.2.1.1 ht.1
      (fun a ha => ht.2.2 a (mem_append_left _ ha) x (by simp))

end TrimmedKeyl487
