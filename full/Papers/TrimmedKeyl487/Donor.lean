import Papers.TrimmedKeyl487.Doubled

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def dominatedBy (t u : Diagram d n) :=
  ∀ k, weightPrefix k (rows t) ≤ weightPrefix k (rows u)

theorem weightPrefixSucc (lam : Fin d → ℕ) (i : Fin d) :
    weightPrefix (i.val+1) lam = weightPrefix i.val lam + lam i := by
  have he : Finset.univ.filter (fun l : Fin d => l.val < i.val + 1) =
      insert i (Finset.univ.filter (fun l : Fin d => l.val < i.val)) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [weightPrefix,he,Finset.sum_insert (by simp),Nat.add_comm]
  rfl

theorem weightPrefixFull (t : Diagram d n) : weightPrefix d (rows t) = n := by
  simp [weightPrefix,rowsSize]

theorem earliestDeficit (t u : Diagram d n) (hne : t ≠ u) :
    ∃ i, rows t i < rows u i ∧ ∀ l < i, rows t i < rows t l := by
  let S := Finset.univ.filter (fun i => rows t i < rows u i)
  have hs : S.Nonempty := by
    by_contra hc
    have hge : ∀ i, rows u i ≤ rows t i :=
      fun i => le_of_not_gt fun h => hc ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    apply hne
    apply rowsInjective
    funext i
    apply le_antisymm _ (hge i)
    by_contra! h
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => hge l) ⟨i,Finset.mem_univ _,h⟩
    rw [rowsSize,rowsSize] at hh
    exact (lt_irrefl _) hh
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S Fin.val hs
  have hti := (Finset.mem_filter.mp hi).2
  refine ⟨i,hti,fun l hl => ?_⟩
  have hge : rows u l ≤ rows t l := le_of_not_gt fun h =>
    (not_le.mpr hl) (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact lt_of_lt_of_le hti ((rowsAntitone u hl.le).trans hge)

theorem donorRow (t u : Diagram d n) (h : dominatedBy t u)
    (i : Fin d) (hi : rows t i < rows u i) :
    ∃ j : Fin d, i < j ∧ 0 < rows t j ∧ (∀ l > j, rows t l < rows t j) ∧
      ∀ k, i.val < k → k ≤ j.val → weightPrefix k (rows t) < weightPrefix k (rows u) := by
  let S := (Finset.range (d+1)).filter (fun k =>
    i.val < k ∧ weightPrefix k (rows t) = weightPrefix k (rows u))
  have hd : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    i.isLt,by rw [weightPrefixFull,weightPrefixFull]⟩
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image S id ⟨d,hd⟩
  obtain ⟨hm',him,he⟩ := Finset.mem_filter.mp hm
  have hmd : m ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
  have hmi : i.val + 1 < m := by
    have hs := h i.val
    by_contra! hn
    rw [show m = i.val + 1 by omega,weightPrefixSucc,weightPrefixSucc] at he
    omega
  let j : Fin d := ⟨m-1,by omega⟩
  have hj : j.val + 1 = m := by dsimp [j]; omega
  have hlt (k : ℕ) (hk : i.val < k) (hkj : k ≤ j.val) :
      weightPrefix k (rows t) < weightPrefix k (rows u) := by
    refine lt_of_le_of_ne (h k) fun e => ?_
    have hh : m ≤ k := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk,e⟩)
    omega
  have hji : i < j := by omega
  have hmore : rows u j < rows t j := by
    have hl := hlt j.val hji le_rfl
    rw [← hj,weightPrefixSucc,weightPrefixSucc] at he
    omega
  refine ⟨j,hji,Nat.zero_lt_of_lt hmore,?_,hlt⟩
  intro l hl
  let r : Fin d := ⟨m,by omega⟩
  have hx := h (r.val+1)
  rw [weightPrefixSucc,weightPrefixSucc,show r.val = m from rfl,he] at hx
  exact lt_of_le_of_lt ((rowsAntitone t (show r ≤ l by change m ≤ l.val; omega)).trans
    ((Nat.le_of_add_le_add_left hx).trans (rowsAntitone u (show j ≤ r by change j.val ≤ m; omega)))) hmore

end
end TrimmedKeyl487
