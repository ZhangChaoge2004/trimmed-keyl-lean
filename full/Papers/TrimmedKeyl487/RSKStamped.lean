import Papers.TrimmedKeyl487.RSKOrdered

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskLetter (a : α ×ₗ ℕ) := (ofLex a).1

def rskEarlier (a b : α ×ₗ ℕ) : Prop :=
  rskLetter a = rskLetter b → (ofLex a).2 < (ofLex b).2

theorem rskLaterLT {a x : α ×ₗ ℕ} (h : rskEarlier a x) :
    x < a ↔ rskLetter x < rskLetter a := by
  rw [Prod.Lex.lt_iff]
  exact ⟨fun e => e.elim id (fun p => (not_lt_of_ge (h p.1.symm).le p.2).elim),Or.inl⟩

theorem rskForgetRow {x : α ×ₗ ℕ} {r : List (α ×ₗ ℕ)}
    (hx : ∀ a ∈ r, rskEarlier a x) :
    rskRow (rskLetter x) (r.map rskLetter) =
      ((rskRow x r).1.map rskLetter,(rskRow x r).2.map rskLetter) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨ha,hr⟩ := forall_mem_cons.mp hx
    by_cases h : x < a
    · simp only [map_cons,rskRow,h,(rskLaterLT ha).mp h,↓reduceIte,Option.map_some]
    · simp only [map_cons,rskRow,h,mt (rskLaterLT ha).mpr h,↓reduceIte,ih hr]

end TrimmedKeyl487
