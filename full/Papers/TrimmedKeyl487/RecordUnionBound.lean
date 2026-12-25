import Papers.TrimmedKeyl487.DiscardRealCut

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

theorem recordUnionBound {M : ℕ} (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (hn : 0 < n)
    (hr : ρ.rank ≤ r) (L : Fin M → CMatrix (Fin d)) (ha : ∀ i, (L i).IsHermitian)
    (hb : ∀ i, ‖L i‖ ≤ 1) (hf : ∀ i, ((centered (L i))ᴴ * centered (L i)).trace.re ≤ F)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    (recordLaw hp n).real (badList ρ L ε) ≤ Real.exp (-Real.log 8*n*ε/8) +
      2*M*listTailTerm n ε ((min (cutoff d n) r : ℕ)*F) := by
  let := recordProbability hp n hρ
  let P (i : Fin M) : Set (Outcome d n) :=
    {z | (jCount z : ℝ) ≤ n*ε/8 ∧ ε < TKBounds.queryError decoder ρ (L i) z}
  let Q (i : Fin M) : Set (Outcome d n) :=
    {z | (jCount z : ℝ) ≤ n*ε/8 ∧ ε < -TKBounds.queryError decoder ρ (L i) z}
  let b := listTailTerm n ε ((min (cutoff d n) r : ℕ)*F)
  have hs : badList (n:=n) ρ L ε ⊆ {z | n*ε/8 < (jCount z : ℝ)} ∪ ⋃ i, (P i ∪ Q i) := by
    rintro z ⟨i,hi⟩
    rcases lt_or_ge (n*ε/8) (jCount z : ℝ) with h | h
    · exact Or.inl h
    right
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    rcases lt_abs.mp hi with h' | h'
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr ⟨h,h'⟩
  obtain ⟨_,_,hc,hd,hu⟩ := discardRealTail hp hρ n (show 0 ≤ n*ε/8 by positivity)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ?_ ?_
  · rw [hc,show -Real.log 8*n*ε/8 = -Real.log 8*(n*ε/8) by ring]
    exact hd.trans hu
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _i : Fin M, (b+b) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hr'⟩ := halfQueryTails hp hρ hn hr (ha i) (hb i) (hf i) he he1
        exact (measureReal_union_le _ _).trans (add_le_add hl hr')
      _ = _ := by simp [b]; ring

end
end TrimmedKeyl487
