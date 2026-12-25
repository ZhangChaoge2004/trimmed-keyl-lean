import Papers.TrimmedKeyl487.RSKCompositionWitness
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

abbrev RSKIndexSets (n : ℕ) (c : Composition ℓ) :=
  {S : Fin c.length → Finset (Fin n) //
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ ∀ i, (S i).card = c.blocksFun i}

abbrev RSKLabels (S : RSKIndexSets n c) :=
  ∀ i, Fin (c.blocksFun i) ≃ ↥(S.val i)

abbrev RSKSlots (c : Composition ℓ) := Σ i, Fin (c.blocksFun i)

def rskSortedLabels (S : RSKIndexSets n c) : RSKLabels S :=
  fun i => ((S.val i).orderIsoOfFin (S.property.2 i)).toEquiv

theorem rskLabelsCard (S : RSKIndexSets n c) :
    Fintype.card (RSKLabels S) = ∏ i, (c.blocksFun i).factorial := by
  unfold RSKLabels
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_equiv (rskSortedLabels S i),Fintype.card_fin]

end TrimmedKeyl487
