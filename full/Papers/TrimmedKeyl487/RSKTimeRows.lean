import Papers.TrimmedKeyl487.RSKPrefix

namespace TrimmedKeyl487
open List
variable {α : Type}

theorem rskWordAppend (t u : List (List α)) :
    rskWord (t ++ u) = rskWord u ++ rskWord t := by
  induction t with
  | nil => simp [rskWord]
  | cons r t ih => simp only [cons_append,rskWord,ih,append_assoc]

theorem rskTimeWithin {t : List (List (α ×ₗ ℕ))} (ht : (rskWord t).Pairwise rskEarlier)
    {r : List (α ×ₗ ℕ)} (hr : r ∈ t) : r.Pairwise rskEarlier := by
  obtain ⟨p,q,h⟩ := mem_iff_append.mp hr
  rw [h,rskWordAppend,rskWord,pairwise_append,pairwise_append] at ht
  exact ht.1.2.1

theorem rskTimeBetween (p m s : List (List (α ×ₗ ℕ))) (r q : List (α ×ₗ ℕ))
    (ht : (rskWord (p ++ r :: (m ++ q :: s))).Pairwise rskEarlier)
    {a b : α ×ₗ ℕ} (ha : a ∈ r) (hb : b ∈ q) :
    rskLetter a = rskLetter b → (ofLex b).2 < (ofLex a).2 := by
  rw [rskWordAppend,rskWord,rskWordAppend,rskWord,pairwise_append,pairwise_append] at ht
  exact fun e => ht.1.2.2 b (mem_append_left _ (mem_append_right _ hb)) a ha e.symm

end TrimmedKeyl487
