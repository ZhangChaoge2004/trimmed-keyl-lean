import Papers.TrimmedKeyl487.Donor
import Papers.TrimmedKeyl487.LeadingExchange

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def upMove (t s : Diagram d n) :=
  ∃ (mu : Fin d → ℕ) (i j : Fin d), i < j ∧ Antitone mu ∧
    rows t = addRow mu j ∧ rows s = addRow mu i

theorem weightPrefixAdd (k : ℕ) (mu : Fin d → ℕ) (i : Fin d) :
    weightPrefix k (addRow mu i) = (if i.val < k then 1 else 0) + weightPrefix k mu := by
  simp [weightPrefix,addRow,Finset.sum_add_distrib]

theorem weightCostAdd (mu : Fin d → ℕ) (i : Fin d) :
    weightCost (addRow mu i) = i.val + weightCost mu := by
  simp [weightCost,addRow,Nat.mul_add,Finset.sum_add_distrib]

theorem upCost {t s : Diagram d n} (h : upMove t s) :
    weightCost (rows s) < weightCost (rows t) := by
  obtain ⟨mu,i,j,hij,_,ht,hs⟩ := h
  rw [ht,hs,weightCostAdd,weightCostAdd]
  exact Nat.add_lt_add_right hij _

theorem upDominates {t s : Diagram d n} (h : upMove t s) : dominatedBy t s := by
  obtain ⟨mu,i,j,hij,_,ht,hs⟩ := h
  intro k
  rw [ht,hs,weightPrefixAdd,weightPrefixAdd]
  split_ifs <;> omega

theorem donorCorner (t : Diagram d n) (j : Fin d) (hj : 0 < rows t j)
    (hl : ∀ l > j, rows t l < rows t j) :
    ∃ mu : Fin d → ℕ, Antitone mu ∧ rows t = addRow mu j := by
  let mu := fun l => rows t l - if l = j then 1 else 0
  refine ⟨mu,?_,?_⟩
  · intro x y hxy
    rcases hxy.eq_or_lt with h|h
    · rw [h]
    have hm := rowsAntitone t hxy
    by_cases hx : x = j
    · subst x
      have hh := hl y h
      simp only [mu,ite_true,ite_eq_right h.ne']
      omega
    · simp only [mu,ite_eq_right hx]
      omega
  · funext l
    simp only [addRow,mu]
    split_ifs with h
    · subst l
      omega
    · omega

theorem upStep (t u : Diagram d n) (h : dominatedBy t u) (hne : t ≠ u) :
    ∃ s : Diagram d n, upMove t s ∧ dominatedBy s u := by
  obtain ⟨i,hi,hprev⟩ := earliestDeficit t u hne
  obtain ⟨j,hij,hj,hl,hstrict⟩ := donorRow t u h i hi
  obtain ⟨mu,hmu,ht⟩ := donorCorner t j hj hl
  have ha : Antitone (addRow mu i) := by
    intro x y hxy
    rcases hxy.eq_or_lt with h'|h'
    · rw [h']
    have hm := hmu hxy
    by_cases hy : y = i
    · subst y
      have hx := hprev x h'
      rw [ht] at hx
      simp only [addRow,ite_eq_right hij.ne,ite_eq_right (lt_trans h' hij).ne,zero_add] at hx
      simp only [addRow,ite_eq_right h'.ne,ite_true]
      omega
    · simp only [addRow,ite_eq_right hy]
      omega
  have hn : ∑ l, addRow mu i l = n := by
    have he := rowsSize t
    rw [ht] at he
    simpa [addRow,Finset.sum_add_distrib] using he
  let s : Diagram d n := ⟨addRow mu i,ha,hn⟩
  refine ⟨s,⟨mu,i,j,hij,hmu,ht,rfl⟩,?_⟩
  intro k
  have hh := h k
  have hx := hstrict k
  rw [ht,weightPrefixAdd] at hh hx
  change weightPrefix k (addRow mu i) ≤ _
  rw [weightPrefixAdd]
  split_ifs at * <;> omega

theorem upCover (t u : Diagram d n) (h : dominatedBy t u) (hne : t ≠ u)
    (hc : ∀ s, dominatedBy t s → dominatedBy s u → s = t ∨ s = u) : upMove t u := by
  obtain ⟨s,hs,hu⟩ := upStep t u h hne
  rcases hc s (upDominates hs) hu with he|he
  · subst s
    exact False.elim ((lt_irrefl _) (upCost hs))
  · exact he ▸ hs

end
end TrimmedKeyl487
