import Papers.TrimmedKeyl487.RSKLine

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskHeightZero {t : List (List α)} (ht : rskColumns t) :
    rskHeight t 0 = t.length := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    rw [rskColumns] at ht
    rw [rskHeightCons,ite_eq_left (length_pos_iff.mpr ht.1),ih ht.2.2,length_cons,add_comm]

theorem rskLineExt {β : Type} {d : ℕ} {t u : List (List β)}
    (ht : ∀ r ∈ t, r ≠ []) (hu : ∀ r ∈ u, r ≠ []) (h : t.length ≤ d) (k : u.length ≤ d)
    (he : ∀ i : Fin d, rskLine t i.val = rskLine u i.val) : t = u := by
  induction d generalizing t u with
  | zero => simp_all
  | succ d ih =>
    have hf := he 0
    cases t <;> cases u
    · rfl
    · exact ((forall_mem_cons.mp hu).1 hf.symm).elim
    · exact ((forall_mem_cons.mp ht).1 hf).elim
    · exact congrArg₂ List.cons hf (ih (forall_mem_cons.mp ht).2 (forall_mem_cons.mp hu).2
        (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ k) (fun i => he i.succ))

theorem rskNonemptyRows {t : List (List α)} (ht : rskColumns t) :
    ∀ r ∈ t, r ≠ [] := by
  induction t with
  | nil => simp
  | cons r t ih =>
    rw [rskColumns] at ht
    exact forall_mem_cons.mpr ⟨ht.1,ih ht.2.2⟩

end TrimmedKeyl487
