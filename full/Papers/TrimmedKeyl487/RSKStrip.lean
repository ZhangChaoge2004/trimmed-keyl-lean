import Papers.TrimmedKeyl487.RSKNonempty

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskStrip (h : rskPositions w S) :
    ∃ b ≤ k, ∃ T : Fin b → Finset (Fin n), rskPositions w T ∧
      (∀ i, (T i).Nonempty) ∧ rskSize T = rskSize S := by
  let A := rskActive S
  let b := Fintype.card (↥A)
  let e : Fin b ≃ ↥A := (Fintype.equivFin (↥A)).symm
  let f : Fin b → Fin k := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have hb : b ≤ k := by
    rw [show b = A.card by simp [b]]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨b,hb,S ∘ f,rskRestrict f hf h,fun i => ?_,?_⟩
  · exact (Finset.mem_filter.mp (e i).property).2
  · exact (e.sum_comp (fun a => (S a.val).card)).trans
      ((Finset.sum_finset_coe (fun i => (S i).card) A).trans (rskActiveSum S))

end TrimmedKeyl487
