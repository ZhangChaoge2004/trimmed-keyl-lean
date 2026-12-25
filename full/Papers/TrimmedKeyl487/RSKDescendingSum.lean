import Papers.TrimmedKeyl487.RSKReverseOrder

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

theorem rskDescendingSum (w : Fin n → Fin d) (z : ℝ) :
    (∑ σ : Equiv.Perm (Fin n), if StrictAnti (w ∘ σ) then z else 0) =
      if (List.ofFn w).Nodup then z else 0 := by
  by_cases hd : (List.ofFn w).Nodup <;> simp [rskReverseUnique,hd]

theorem rskRepeatNoDescending (w : Fin n → Fin d) (h : ¬ (List.ofFn w).Nodup)
    (σ : Equiv.Perm (Fin n)) : ¬ StrictAnti (w ∘ σ) :=
  fun he => h ((rskReverseUnique w σ).mp he).1

end TrimmedKeyl487
