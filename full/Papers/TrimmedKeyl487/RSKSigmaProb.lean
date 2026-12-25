import Papers.TrimmedKeyl487.RSKProbRestrict

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskSigmaProb (p : Fin d → ℝ) (c : Composition ℓ)
    (Q : ∀ i, (Fin (c.blocksFun i) → Fin d) → Prop) :
    rskProb p (fun w : RSKSlots c → Fin d => ∀ i, Q i (fun j => w ⟨i,j⟩)) =
      ∏ i, rskProb p (Q i) := by
  unfold rskProb
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry (fun i (_ : Fin (c.blocksFun i)) => Fin d)) _ _ ?_
  intro w
  change _ =
    ∏ i, if Q i (fun j => w ⟨i,j⟩) then rskWeight p (fun j => w ⟨i,j⟩) else 0
  split
  · next h =>
      simp only [h,↓reduceIte,rskWeight]
      exact Fintype.prod_sigma _
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end TrimmedKeyl487
