import Papers.TrimmedKeyl487.RSKProb

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

theorem rskPermWeight (p : Fin d → ℝ) (w : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    rskWeight p (w ∘ σ) = rskWeight p w :=
  Equiv.prod_comp σ (fun i => p (w i))

theorem rskPermMass (p : Fin d → ℝ) (Q : (Fin n → Fin d) → Prop)
    (σ : Equiv.Perm (Fin n)) : rskProb p (fun w => Q (w ∘ σ)) = rskProb p Q := by
  unfold rskProb
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ ?_
  intro w
  change (if Q (w ∘ σ) then rskWeight p w else 0) =
    if Q (w ∘ σ) then rskWeight p (w ∘ σ) else 0
  rw [rskPermWeight]

end TrimmedKeyl487
