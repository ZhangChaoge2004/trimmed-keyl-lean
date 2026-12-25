import Papers.TrimmedKeyl487.RSKThreshold

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPickRow {r u : List α} (h : rskCover r u)
    (p : RSKPack (k:=k) (rskLast r) w m) :
    RSKPack (k:=k) (rskLast u) (r ++ w) (min k r.length + m) := by
  have hl (j : Fin (r.take k).length) : j.val < k ∧ j.val < r.length := by
    exact lt_min_iff.mp (lt_of_lt_of_eq j.isLt length_take)
  let f : Fin (r.take k).length → Fin k := fun j => ⟨j.val,(hl j).1⟩
  have hf : Injective f := fun i j e => Fin.ext (congrArg (fun z : Fin k => z.val) e)
  have hs : ∀ j, ((r.take k).get j : WithTop α) < rskLast u (f j) := by
    intro j
    rw [get_eq_getElem,getElem_take]
    exact rskLastAbove h (f j) (hl j).2
  have ht : ∀ j, rskLast r (f j) = ((r.take k).get j : WithTop α) := by
    intro j
    simp [f,rskLast,(hl j).2,getElem_take]
  have ho : ∀ i, (∀ j, f j ≠ i) → rskLast u i = rskLast r i := by
    intro i hi
    have hr : ¬ i.val < r.length := fun e =>
      hi ⟨i.val,by rw [length_take]; exact lt_min i.isLt e⟩ (Fin.ext rfl)
    have hu : ¬ i.val < u.length := fun e => hr (lt_of_lt_of_le e (rskCoverLength h))
    simp [rskLast,hu,hr]
  have he := rskPick (r.take k) f hf hs ht ho (rskPackSkip (r.drop k) p)
  rwa [← append_assoc,take_append_drop,length_take] at he

end TrimmedKeyl487
