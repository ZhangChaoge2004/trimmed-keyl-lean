import Papers.TrimmedKeyl487.RSKDepth

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskInsertRestore {x z : α} {t u : List (List α)}
    (ht : rskColumns t) (hu : rskColumns u) (hot : rskOrdered t) (hou : rskOrdered u)
    (hd : rskDepth x t = rskDepth z u) (he : rskInsert x t = rskInsert z u) :
    x = z ∧ t = u := by
  induction t generalizing x z u with
  | nil =>
    obtain ⟨hz,hu⟩ := rskRestoreNil (x := x) hu hd.symm he.symm
    exact ⟨hz.symm,hu.symm⟩
  | cons r t ih =>
    cases u with
    | nil => exact rskRestoreNil ht hd he
    | cons s u =>
      rw [rskInsert,rskInsert] at he
      rw [rskDepth,rskDepth] at hd
      rw [rskColumns] at ht hu
      obtain ⟨hr,hot⟩ := forall_mem_cons.mp hot
      obtain ⟨hs,hou⟩ := forall_mem_cons.mp hou
      obtain ⟨hrow,htail⟩ := List.cons.inj he
      cases hx : (rskRow x r).1 <;> cases hz : (rskRow z s).1 <;>
        simp only [hx,hz,Nat.succ.injEq,Nat.succ_ne_zero,Nat.zero_ne_add_one] at hd htail
      · obtain ⟨hxz,hrs⟩ := rskRowRestore hr hs (hx.trans hz.symm) hrow
        exact ⟨hxz,congrArg₂ List.cons hrs htail⟩
      · obtain ⟨hxy,htu⟩ := ih ht.2.2 hu.2.2 hot hou hd htail
        obtain ⟨hxz,hrs⟩ := rskRowRestore hr hs
          (hx.trans ((congrArg some hxy).trans hz.symm)) hrow
        exact ⟨hxz,congrArg₂ List.cons hrs htu⟩

end TrimmedKeyl487
