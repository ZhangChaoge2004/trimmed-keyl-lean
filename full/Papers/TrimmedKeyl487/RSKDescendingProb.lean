import Papers.TrimmedKeyl487.RSKConditionalMass

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

theorem rskDescendingIdentity (p : Fin d → ℝ) (n : ℕ) :
    (n.factorial : ℝ) * rskProb p (fun w : Fin n → Fin d => StrictAnti w) =
      rskProb p (fun w : Fin n → Fin d => (List.ofFn w).Nodup) := by
  simpa only [true_and] using
    rskAverageMass p (fun _ : Fin n → Fin d => True) (fun _ _ => Iff.rfl)

theorem rskDescendingProb (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n : ℕ) : rskProb p (fun w : Fin n → Fin d => StrictAnti w) ≤ 1 / (n.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < (n.factorial : ℝ)),mul_comm,rskDescendingIdentity]
  exact rskProbBound p hp hn _

end TrimmedKeyl487
