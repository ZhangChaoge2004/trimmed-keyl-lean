import Papers.TrimmedKeyl487.RSKSecondMove

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPackKnuth {u v : List α} (h : RSKKnuth u v) (s : Fin k → WithTop α)
    (w : List α) (m : ℕ) : RSKPack s (u ++ w) m ↔ RSKPack s (v ++ w) m := by
  induction h generalizing s w m with
  | refl => rfl
  | one hxy hyz => exact rskFirstMove hxy hyz
  | two hxy hyz => exact rskSecondMove hxy hyz
  | left p _ ih =>
    rw [append_assoc,append_assoc]
    exact ⟨rskPackPrefix p (fun t n => (ih t w n).mp),
      rskPackPrefix p (fun t n => (ih t w n).mpr)⟩
  | right q _ ih =>
    rw [append_assoc,append_assoc]
    exact ih s (q ++ w) m
  | symm _ ih => exact (ih s w m).symm
  | trans _ _ ih ig => exact (ih s w m).trans (ig s w m)

theorem rskPackRead : RSKPack s w m ↔ RSKPack s (rskWord (rskTable w)) m := by
  simpa using rskPackKnuth (rskTableKnuth w) s [] m

end TrimmedKeyl487
