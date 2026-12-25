import Papers.TrimmedKeyl487.PauliBudget

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}
variable (e : Fin s ⊕ Fin t ≃ Fin n)

def supportIndex : Fin (2^n) ≃ Fin (2^s) × Fin (2^t) :=
  (bitIndex n).trans ((Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin s) (Fin t) (Fin 2)).trans
      (Equiv.prodCongr (bitIndex s).symm (bitIndex t).symm)))

def keptWord (w : Fin n → Fin 4) := fun i => w (e (Sum.inl i))

def outsideWord (w : Fin n → Fin 4) := fun j => w (e (Sum.inr j))

def supportedWord (w : Fin n → Fin 4) := ∀ j, outsideWord e w j = 0

theorem supportLeft (x : Fin (2^n)) (i : Fin s) :
    bitIndex s (supportIndex e x).1 i = bitIndex n x (e (Sum.inl i)) := by
  simp [supportIndex,Equiv.arrowCongr]

theorem supportRight (x : Fin (2^n)) (i : Fin t) :
    bitIndex t (supportIndex e x).2 i = bitIndex n x (e (Sum.inr i)) := by
  simp [supportIndex,Equiv.arrowCongr]

theorem keptNonidentity {w : Fin n → Fin 4} (hs : supportedWord e w)
    (hw : ∃ i, w i ≠ 0) : ∃ i, keptWord e w i ≠ 0 := by
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl u => exact ⟨u,hi⟩
  | inr v => exact (hi (hs v)).elim

end
end TrimmedKeyl487
