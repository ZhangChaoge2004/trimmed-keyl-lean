import Papers.TrimmedKeyl487.RSKRemove

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

theorem rskFamilyPull (ha : ∀ b ∈ u, a < b) (h : RSKFamily f s (a :: u) S)
    (hi : a ∈ S i) : RSKFamily f (update s i (f a)) u (rskRemove a S) := by
  have hm (j) (b) (hb : b ∈ rskRemove a S j) : b ∈ u ∧ b ∈ S j := by
    obtain ⟨hn,hb'⟩ := Finset.mem_erase.mp hb
    exact ⟨(mem_cons.mp (h.mem j b hb')).resolve_left hn,hb'⟩
  constructor
  · exact fun j b hb => (hm j b hb).1
  · intro j b hb
    obtain ⟨hu,hb'⟩ := hm j b hb
    by_cases hj : j = i
    · subst j
      rw [update_self,WithTop.coe_lt_coe]
      exact h.desc i a hi b hb' (ha b hu)
    · rw [update_of_ne hj]
      exact h.below j b hb'
  · exact fun j b hb c hc => h.desc j b (hm j b hb).2 c (hm j c hc).2
  · exact fun j l b hj hl => h.unique j l b (hm j b hj).2 (hm l b hl).2

theorem rskFamilyDrop (h : RSKFamily f s (a :: u) S) (hn : ¬ ∃ i, a ∈ S i) :
    RSKFamily f s u S := by
  refine ⟨?_,h.below,h.desc,h.unique⟩
  intro j b hb
  exact (mem_cons.mp (h.mem j b hb)).resolve_left fun he => hn ⟨j,he ▸ hb⟩

end TrimmedKeyl487
