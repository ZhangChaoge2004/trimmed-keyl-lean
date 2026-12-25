import Papers.TrimmedKeyl487.RSKHeight

namespace TrimmedKeyl487
open List
variable {α : Type}

theorem rskColumnsSum (k : ℕ) (t : List (List α)) :
    (∑ j ∈ Finset.range k, rskHeight t j) = rskMass k t := by
  induction t with
  | nil => simp [rskHeight,rskMass]
  | cons r t ih =>
    simp only [rskHeightCons,Finset.sum_add_distrib,rskRowColumns,ih]
    rfl

theorem rskHeightOfShape {β : Type} {t : List (List α)} {u : List (List β)}
    (he : t.map List.length = u.map List.length) (j : ℕ) :
    rskHeight t j = rskHeight u j := by
  have hr {γ : Type} (s : List (List γ)) :
      rskHeight s j = ((s.map List.length).filter (fun x => j < x)).length := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [rskHeightCons,ih,map_cons]
      by_cases h : j < a.length <;> simp [h,Nat.add_comm]
  rw [hr,hr,he]

end TrimmedKeyl487
