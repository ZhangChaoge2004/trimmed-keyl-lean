import Papers.TrimmedKeyl487.RSKSigmaProb

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskDisjointProb (p : Fin d → ℝ) (hn : ∑ i, p i = 1)
    (S : RSKIndexSets n c) (e : RSKLabels S)
    (Q : ∀ i, (Fin (c.blocksFun i) → Fin d) → Prop) :
    rskProb p (fun w : Fin n → Fin d => ∀ i, Q i (fun j => w (e i j).val)) =
      ∏ i, rskProb p (Q i) :=
  (rskProbRestrict p hn (rskLabelMap S e)
    (fun w => ∀ i, Q i (fun j => w ⟨i,j⟩))).trans (rskSigmaProb p c Q)

theorem rskPositionsSorted (S : RSKIndexSets n c) (w : Fin n → Fin d) :
    rskPositions w S.val ↔ ∀ i, StrictAnti (fun j => w (rskSortedLabels S i j).val) := by
  constructor
  · intro h i a b hab
    exact h.2 i _ (rskSortedLabels S i a).property _ (rskSortedLabels S i b).property
      (((S.val i).orderIsoOfFin (S.property.2 i)).strictMono hab)
  · intro h
    refine ⟨S.property.1,?_⟩
    intro i a ha b hb hab
    let e := (S.val i).orderIsoOfFin (S.property.2 i)
    have ht := e.symm.strictMono (show (⟨a,ha⟩ : ↥(S.val i)) < ⟨b,hb⟩ from hab)
    have hf := h i ht
    change w (e (e.symm ⟨b,hb⟩)).val < w (e (e.symm ⟨a,ha⟩)).val at hf
    simpa using hf

end TrimmedKeyl487
