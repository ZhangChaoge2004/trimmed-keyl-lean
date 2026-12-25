import Papers.TrimmedKeyl487.RSKLabelImage

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}

theorem rskPackSurjective :
    Function.Surjective (rskPack (n := n) (c := c)) := by
  intro g
  let S : RSKIndexSets n c := ⟨rskPart g,rskPartsDisjoint g,rskPartCard g⟩
  let f : ∀ i, Fin (c.blocksFun i) → ↥(S.val i) :=
    fun i j => ⟨g ⟨i,j⟩,(rskMemPart g i _).mpr ⟨j,rfl⟩⟩
  have hb (i) : Function.Bijective (f i) := by
    constructor
    · intro x y h
      have he : g ⟨i,x⟩ = g ⟨i,y⟩ := congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj (g.injective he)).2
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj⟩ := (rskMemPart g i x).mp hx
      exact ⟨j,Subtype.ext hj⟩
  exact ⟨⟨S,fun i => Equiv.ofBijective (f i) (hb i)⟩,rfl⟩

noncomputable def rskLabelEquiv (n : ℕ) (c : Composition ℓ) :
    (Σ S : RSKIndexSets n c, RSKLabels S) ≃ (RSKSlots c ↪ Fin n) :=
  Equiv.ofBijective rskPack ⟨rskPackInjective,rskPackSurjective⟩

theorem rskLabelEquivApply (S : RSKIndexSets n c) (e : RSKLabels S) :
    rskLabelEquiv n c ⟨S,e⟩ = rskLabelMap S e := rfl

end TrimmedKeyl487
