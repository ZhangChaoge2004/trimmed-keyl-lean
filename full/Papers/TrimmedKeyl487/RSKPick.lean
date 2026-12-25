import Papers.TrimmedKeyl487.RSKReadBound

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPick (r : List α) (f : Fin r.length → Fin k) (hf : Injective f)
    (hs : ∀ j, (r.get j : WithTop α) < s (f j))
    (ht : ∀ j, t (f j) = (r.get j : WithTop α))
    (ho : ∀ i, (∀ j, f j ≠ i) → s i = t i)
    (p : RSKPack t w m) : RSKPack s (r ++ w) (r.length + m) := by
  induction r generalizing s with
  | nil =>
    have he : s = t := funext fun i => ho i (by simp)
    simpa only [he,nil_append,length_nil,Nat.zero_add] using p
  | cons a r ih =>
    let g : Fin r.length → Fin k := fun j => f j.succ
    have hg : Injective g := fun _ _ e => Fin.succ_injective _ (hf e)
    rw [cons_append,length_cons,Nat.succ_add]
    refine .take (f 0) (hs 0) (ih g hg ?_ ?_ ?_)
    · intro j
      have hn : g j ≠ f 0 := hf.ne (Fin.succ_ne_zero j)
      rw [update_of_ne hn]
      exact hs j.succ
    · exact fun j => ht j.succ
    · intro i hi
      by_cases he : i = f 0
      · subst i
        rw [update_self]
        exact (ht 0).symm
      · rw [update_of_ne he]
        apply ho i
        intro j
        exact Fin.cases (Ne.symm he) hi j

end TrimmedKeyl487
