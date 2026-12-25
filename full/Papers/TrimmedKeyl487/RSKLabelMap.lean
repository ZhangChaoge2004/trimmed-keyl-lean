import Papers.TrimmedKeyl487.RSKIndexSets

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

def rskLabelMap (S : RSKIndexSets n c) (e : RSKLabels S) : RSKSlots c ↪ Fin n where
  toFun z := (e z.1 z.2).val
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change (e i x).val = (e j y).val at h
    have hij : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (S.property.1 hn) (e i x).property
        (h.symm ▸ (e j y).property)
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective (Subtype.ext h))

theorem rskLabelMapMem (S : RSKIndexSets n c) (e : RSKLabels S)
    (i : Fin c.length) (x : Fin n) :
    x ∈ S.val i ↔ ∃ j, rskLabelMap S e ⟨i,j⟩ = x := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (e i).surjective ⟨x,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (e i j).property

end TrimmedKeyl487
