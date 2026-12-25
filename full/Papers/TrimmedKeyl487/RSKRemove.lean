import Papers.TrimmedKeyl487.RSKPackFamily

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

def rskRemove (a : ι) (S : Fin k → Finset ι) := fun j => (S j).erase a

theorem rskRestore (h : RSKFamily f s u S) (hi : a ∈ S i) :
    rskAdd a i (rskRemove a S) = S := by
  funext j
  ext b
  rw [rskAddMem,rskRemove,Finset.mem_erase]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨_,hb⟩)
    · exact hi
    · exact hb
  · intro hb
    by_cases he : b = a
    · subst b; exact Or.inl ⟨h.unique j i a hb hi,rfl⟩
    · exact Or.inr ⟨he,hb⟩

theorem rskRemoveSize (h : RSKFamily f s u S) (hi : a ∈ S i) :
    rskSize S = rskSize (rskRemove a S) + 1 := by
  have hn : a ∉ rskRemove a S i := by simp [rskRemove]
  have he := rskAddSize hn
  rwa [rskRestore h hi] at he

end TrimmedKeyl487
