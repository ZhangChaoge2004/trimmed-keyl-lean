import Papers.TrimmedKeyl487.RSKPackSplit

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskAvailable (p : RSKPack s w m) (hw : w.Pairwise (· ≤ ·)) (b : Finset (Fin k))
    (hb : ∀ i ∉ b, ∀ a ∈ w, s i ≤ (a : WithTop α)) : m ≤ b.card := by
  induction p generalizing b with
  | nil => exact Nat.zero_le _
  | skip a _ ih =>
    exact ih (pairwise_cons.mp hw).2 b (fun i hi x hx => hb i hi x (mem_cons_of_mem _ hx))
  | @take s w m x i hx _ ih =>
    have hi : i ∈ b := by
      by_contra hn
      exact (not_le_of_gt hx) (hb i hn x (by simp))
    rw [← Finset.card_erase_add_one hi]
    refine Nat.succ_le_succ (ih (pairwise_cons.mp hw).2 (b.erase i) ?_)
    intro j hj a ha
    by_cases hji : j = i
    · subst j
      rw [update_self,WithTop.coe_le_coe]
      exact (pairwise_cons.mp hw).1 a ha
    · rw [update_of_ne hji]
      exact hb j (fun e => hj (Finset.mem_erase.mpr ⟨hji,e⟩)) a (mem_cons_of_mem _ ha)

theorem rskRowBound (p : RSKPack s w m) (hw : w.Pairwise (· ≤ ·)) :
    m ≤ min k w.length := by
  refine le_min ?_ (rskPackLength p)
  simpa using rskAvailable p hw Finset.univ (by simp)

end TrimmedKeyl487
