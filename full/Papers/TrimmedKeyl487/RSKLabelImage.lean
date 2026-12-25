import Papers.TrimmedKeyl487.RSKLabelUnique

namespace TrimmedKeyl487
open scoped Classical
variable {n ℓ : ℕ} {c : Composition ℓ}
variable (g : RSKSlots c ↪ Fin n)

def rskPart (i : Fin c.length) : Finset (Fin n) :=
  Finset.univ.image (fun j => g ⟨i,j⟩)

theorem rskMemPart (i : Fin c.length) (x : Fin n) :
    x ∈ rskPart g i ↔ ∃ j, g ⟨i,j⟩ = x := by simp [rskPart]

theorem rskPartsDisjoint : Pairwise (fun i j => Disjoint (rskPart g i) (rskPart g j)) := by
  intro i j hn
  refine Finset.disjoint_left.mpr ?_
  intro x hi hj
  obtain ⟨u,hu⟩ := (rskMemPart g i x).mp hi
  obtain ⟨v,hv⟩ := (rskMemPart g j x).mp hj
  exact hn (congrArg Sigma.fst (g.injective (hu.trans hv.symm)))

theorem rskPartCard (i : Fin c.length) : (rskPart g i).card = c.blocksFun i := by
  have hin : Function.Injective (fun j => g ⟨i,j⟩) := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (g.injective h)).2
  rw [rskPart,Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_fin]

end TrimmedKeyl487
