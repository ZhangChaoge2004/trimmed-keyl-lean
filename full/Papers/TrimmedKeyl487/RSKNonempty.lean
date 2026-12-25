import Papers.TrimmedKeyl487.RSKDiscardWitness

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

def rskActive (S : Fin k → Finset (Fin n)) := Finset.univ.filter fun i => (S i).Nonempty

theorem rskActiveSum (S : Fin k → Finset (Fin n)) :
    (∑ i ∈ rskActive S, (S i).card) = rskSize S := by
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have hn : ¬ (S i).Nonempty := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)

theorem rskRestrict {b : ℕ} (e : Fin b → Fin k) (he : Function.Injective e)
    (h : rskPositions w S) : rskPositions w (S ∘ e) :=
  ⟨fun ⦃_ _⦄ hij => h.1 (he.ne hij),fun i => h.2 (e i)⟩

end TrimmedKeyl487
