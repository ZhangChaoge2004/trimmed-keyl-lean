import Papers.TrimmedKeyl487.RSKStamped

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskForget (t : List (List (α ×ₗ ℕ))) := t.map (List.map rskLetter)

theorem rskForgetInsert {x : α ×ₗ ℕ} {t : List (List (α ×ₗ ℕ))}
    (ht : (rskWord t).Pairwise rskEarlier) (hx : ∀ a ∈ rskWord t, rskEarlier a x) :
    rskForget (rskInsert x t) = rskInsert (rskLetter x) (rskForget t) := by
  induction t generalizing x with
  | nil => rfl
  | cons r t ih =>
    rw [rskWord,pairwise_append] at ht
    have hr : ∀ a ∈ r, rskEarlier a x := fun a ha => hx a (mem_append_right _ ha)
    simp only [rskForget,rskInsert,map_cons,rskForgetRow hr]
    cases hy : (rskRow x r).1 with
    | none => rfl
    | some y =>
      obtain ⟨_,p,q,he,_,_⟩ := rskRowSome hy
      have hm : y ∈ r := by rw [he]; simp
      exact congrArg (List.cons _) (ih ht.1 (fun a ha => ht.2.2 a ha y hm))

end TrimmedKeyl487
