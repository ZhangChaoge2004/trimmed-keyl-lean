import Papers.TrimmedKeyl487.RSKColumnsSum

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskGreene (k : ℕ) (w : List α) :
    IsGreatest {n | RSKPack (fun _ : Fin k => ⊤) w n}
      (∑ j ∈ Finset.range k, rskHeight (rskTable w) j) := by
  rw [rskColumnsSum]
  exact rskMaximum k w

theorem rskStandardGreene (k : ℕ) (w : List α) :
    IsGreatest {n | RSKPack (fun _ : Fin k => ⊤) (rskStandardize w) n}
      (∑ j ∈ Finset.range k, rskHeight (rskTable w) j) := by
  have he := rskGreene k (rskStandardize w)
  simp only [rskHeightOfShape (rskStandardShape w)] at he
  exact he

end TrimmedKeyl487
