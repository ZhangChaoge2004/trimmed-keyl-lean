import Papers.TrimmedKeyl487.RowStabilizer

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

abbrev insideRow (b : Fin k) := Fin.castLE (Nat.le_of_lt_succ (h b).isLt)

theorem stabilizerOutside {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (b : Fin k) (i : Fin d) (j : Fin (h b).val) (hi : (h b).val ≤ i.val) :
    W.val i (insideRow h b j) = 0 := by
  apply stabilizerEntry h hw
  intro he
  exact (not_lt_of_ge hi) ((TKBounds.sameRowsSameColumns h i _ he b).mpr j.isLt)

theorem stabilizerMinorMul {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (b : Fin k) (I : Fin (h b).val → Fin d) (U : CMatrix (Fin d)) :
    (U*W.val).submatrix I (insideRow h b) =
      U.submatrix I (insideRow h b) * W.val.submatrix (insideRow h b) (insideRow h b) := by
  ext i j
  let e := Fin.castLEEmb (Nat.le_of_lt_succ (h b).isLt)
  let f := fun a : Fin d => U (I i) a * W.val a (insideRow h b j)
  have hs : ∑ a ∈ Finset.univ.map e, f a = ∑ a, f a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hn : (h b).val ≤ a.val := by
      by_contra! hl
      exact ha (Finset.mem_map.mpr ⟨⟨a.val,hl⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    exact mul_eq_zero.mpr (.inr (stabilizerOutside h hw b a j hn))
  rw [Finset.sum_map] at hs
  exact hs.symm

end
end TrimmedKeyl487
