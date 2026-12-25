import Papers.TrimmedKeyl487.RSKLabelMap

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

def rskPack (y : Σ S : RSKIndexSets n c, RSKLabels S) : RSKSlots c ↪ Fin n :=
  rskLabelMap y.1 y.2

theorem rskPackInjective :
    Function.Injective (rskPack (n := n) (c := c)) := by
  rintro ⟨S,e⟩ ⟨T,f⟩ h
  change rskLabelMap S e = rskLabelMap T f at h
  have hst : S = T := by
    apply Subtype.ext
    funext i
    apply Finset.ext
    intro x
    rw [rskLabelMapMem S e,rskLabelMapMem T f,h]
  subst T
  have hef : e = f := by
    funext i
    apply Equiv.ext
    intro j
    exact Subtype.ext (congrArg (fun g : RSKSlots c ↪ Fin n => g ⟨i,j⟩) h)
  rw [hef]

end TrimmedKeyl487
