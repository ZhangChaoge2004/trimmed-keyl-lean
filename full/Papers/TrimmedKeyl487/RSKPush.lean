import Papers.TrimmedKeyl487.RSKFamily

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

theorem rskFamilySkip (a : ι) (h : RSKFamily f s u S) : RSKFamily f s (a :: u) S :=
  ⟨fun i b hb => mem_cons_of_mem _ (h.mem i b hb),h.below,h.desc,h.unique⟩

theorem rskFamilyPush (ha : ∀ b ∈ u, a < b) (hx : (f a : WithTop α) < s i)
    (h : RSKFamily f (update s i (f a)) u S) : RSKFamily f s (a :: u) (rskAdd a i S) := by
  have hn (j) {b} (hb : b ∈ S j) : a < b := ha b (h.mem j b hb)
  constructor
  · intro j b hb
    rcases rskAddMem.mp hb with ⟨_,rfl⟩ | he
    · exact mem_cons_self
    · exact mem_cons_of_mem _ (h.mem j b he)
  · intro j b hb
    rcases rskAddMem.mp hb with ⟨rfl,rfl⟩ | he
    · exact hx
    have hh := h.below j b he
    by_cases hj : j = i
    · subst j
      rw [update_self] at hh
      exact lt_trans hh hx
    · rw [update_of_ne hj] at hh
      exact hh
  · intro j b hb c hc hbc
    rcases rskAddMem.mp hb with ⟨rfl,rfl⟩ | hb'
    · rcases rskAddMem.mp hc with ⟨_,rfl⟩ | hc
      · exact (lt_irrefl _ hbc).elim
      · simpa using h.below j c hc
    · rcases rskAddMem.mp hc with ⟨_,rfl⟩ | hc
      · exact (not_lt_of_ge (hn j hb').le hbc).elim
      · exact h.desc j b hb' c hc hbc
  · intro j l b hj hl
    rcases rskAddMem.mp hj with ⟨rfl,rfl⟩ | hj'
    · rcases rskAddMem.mp hl with ⟨he,_⟩ | hl
      · exact he.symm
      · exact (lt_irrefl _ (hn l hl)).elim
    · rcases rskAddMem.mp hl with ⟨_,rfl⟩ | hl
      · exact (lt_irrefl _ (hn j hj')).elim
      · exact h.unique j l b hj' hl

end TrimmedKeyl487
