import Papers.TrimmedKeyl487.RSKInsert

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskOrdered (t : List (List α)) := ∀ r ∈ t, r.Pairwise (· ≤ ·)

theorem rskRowOrder (x : α) {r : List α} (hr : r.Pairwise (· ≤ ·)) :
    (rskRow x r).2.Pairwise (· ≤ ·) := by
  cases ho : (rskRow x r).1 with
  | none =>
    obtain ⟨hp,he⟩ := rskRowNone ho
    rw [he,pairwise_append]
    exact ⟨hr,pairwise_singleton _ _,by simpa using hp⟩
  | some y =>
    obtain ⟨hx,p,q,he,hp,hq⟩ := rskRowSome ho
    rw [he,pairwise_append,pairwise_cons] at hr
    rw [hq,pairwise_append,pairwise_cons]
    refine ⟨hr.1,⟨fun a ha => le_trans hx.le (hr.2.1.1 a ha),hr.2.1.2⟩,?_⟩
    exact fun a ha => forall_mem_cons.mpr ⟨hp a ha,fun b hb =>
      hr.2.2 a ha b (mem_cons_of_mem _ hb)⟩

theorem rskInsertOrder (x : α) {t : List (List α)} (ht : rskOrdered t) :
    rskOrdered (rskInsert x t) := by
  induction t generalizing x with
  | nil => simp [rskOrdered,rskInsert]
  | cons r t ih =>
    obtain ⟨hr,ht⟩ := forall_mem_cons.mp ht
    rw [rskInsert]
    refine forall_mem_cons.mpr ⟨rskRowOrder x hr,?_⟩
    cases (rskRow x r).1 with
    | none => exact ht
    | some y => exact ih y ht

omit [LinearOrder α] in
theorem rskInduct {P : List α → Prop} (hn : P []) (hs : ∀ w x, P w → P (w ++ [x]))
    (w : List α) : P w := by
  suffices ∀ v : List α, P v.reverse from by simpa using this w.reverse
  intro v
  induction v with
  | nil => exact hn
  | cons a v ih => simpa only [reverse_cons] using hs _ a ih

theorem rskTableOrder (w : List α) : rskOrdered (rskTable w) := by
  induction w using rskInduct with
  | hn => simp [rskTable,rskOrdered]
  | hs w x ih => rw [rskSnoc]; exact rskInsertOrder x ih

theorem rskTablePerm (w : List α) : w.Perm (rskWord (rskTable w)) := by
  induction w using rskInduct with
  | hn => exact Perm.refl _
  | hs w x ih => rw [rskSnoc]; exact (ih.append_right [x]).trans (rskInsertPerm _ _)

end TrimmedKeyl487
