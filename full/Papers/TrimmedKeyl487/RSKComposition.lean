import Papers.TrimmedKeyl487.RSKPositiveWitness
import Mathlib.Combinatorics.Enumerative.Composition

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskToComposition {ℓ : ℕ} (h : rskPositions w S)
    (hp : ∀ i, 0 < (S i).card) (hs : rskSize S = ℓ) :
    ∃ c : Composition ℓ, c.length = k ∧
      ∃ T : Fin c.length → Finset (Fin n), rskPositions w T ∧
        ∀ i, (T i).card = c.blocksFun i := by
  let c : Composition ℓ := ⟨List.ofFn (fun i => (S i).card),by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact hp i,by rw [List.sum_ofFn]; exact hs⟩
  have he : c.length = k := List.length_ofFn
  let e := finCongr he
  refine ⟨c,he,S ∘ e,rskRestrict e e.injective h,fun i => ?_⟩
  simp [Composition.blocksFun,c,e,finCongr,List.get_eq_getElem]
  rfl

theorem rskCompositionCount (ℓ : ℕ) :
    Fintype.card (Composition ℓ) = 2 ^ (ℓ-1) :=
  composition_card ℓ

end TrimmedKeyl487
