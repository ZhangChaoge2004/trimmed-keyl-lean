import Papers.TrimmedKeyl487.RSKPermMass

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

theorem rskAverageMass (p : Fin d → ℝ) (Q : (Fin n → Fin d) → Prop)
    (hQ : ∀ (w : Fin n → Fin d) (σ : Equiv.Perm (Fin n)), Q (w ∘ σ) ↔ Q w) :
    (n.factorial : ℝ) * rskProb p (fun w => Q w ∧ StrictAnti w) =
      rskProb p (fun w => Q w ∧ (List.ofFn w).Nodup) := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin n),
        rskProb p (fun w => Q (w ∘ σ) ∧ StrictAnti (w ∘ σ)) := by
      have he (σ : Equiv.Perm (Fin n)) := rskPermMass p (fun w => Q w ∧ StrictAnti w) σ
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
        nsmul_eq_mul]
    _ = _ := by
      unfold rskProb
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : Q w
      · simpa only [hQ,h,true_and] using rskDescendingSum w (rskWeight p w)
      · simp [hQ,h]

end TrimmedKeyl487
