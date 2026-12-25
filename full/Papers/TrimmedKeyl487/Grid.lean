import Papers.TrimmedKeyl487.Representation

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {k d b r : ℕ}

/-- 用自然数列高标记同一形状，跨环境维数时保留同一格子编号。 -/
abbrev fitHeight (g : Fin k → ℕ) (hd : ∀ p, g p ≤ d) : Fin k → Fin (d+1) :=
  fun p => ⟨g p,Nat.lt_succ_of_le (hd p)⟩

abbrev GridIndex (g : Fin k → ℕ) (d : ℕ) := ∀ p, Fin (g p) → Fin d

def gridMatrix (g : Fin k → ℕ) (A : Matrix (Fin d) (Fin b) ℂ) :
    Matrix (GridIndex g d) (GridIndex g b) ℂ :=
  fun I J => ∏ p, ∏ j, A (I p j) (J p j)

theorem gridProduct (g : Fin k → ℕ) (A : Matrix (Fin d) (Fin b) ℂ)
    (B : Matrix (Fin b) (Fin r) ℂ) :
    gridMatrix g (A * B) = gridMatrix g A * gridMatrix g B := by
  classical
  ext I J
  let f := fun p (j : Fin (g p)) (i : Fin b) => A (I p j) i * B i (J p j)
  change (∏ p, ∏ j, ∑ i, f p j i) =
    ∑ K : GridIndex g b, gridMatrix g A I K * gridMatrix g B K J
  simp_rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro K _
  simp only [f,Finset.prod_mul_distrib,gridMatrix]

theorem gridStar (g : Fin k → ℕ) (A : Matrix (Fin d) (Fin b) ℂ) :
    gridMatrix g Aᴴ = (gridMatrix g A)ᴴ := by
  ext I J
  simp [gridMatrix,conjTranspose_apply]

def squarePad (A : Matrix (Fin d) (Fin b) ℂ) : CMatrix (Fin d) :=
  fun i j => if hj : j.val < b then A i ⟨j.val,hj⟩ else 0

theorem padColumn {l : ℕ} (hd : l ≤ d) (hb : l ≤ b) (A : Matrix (Fin d) (Fin b) ℂ)
    (i : Fin d) (j : Fin l) : squarePad A i (Fin.castLE hd j) = A i (Fin.castLE hb j) := by
  unfold squarePad
  rw [dite_eq_left (show (Fin.castLE hd j).val < b from j.isLt.trans_le hb)]
  rfl

theorem rectangularMinor {l : ℕ} (hd : l ≤ d) (hb : l ≤ b) (A : Matrix (Fin d) (Fin b) ℂ)
    (U : CMatrix (Fin b)) (I : Fin l → Fin d) :
    columnMinor hd (squarePad (A*U)) I =
      ∑ J : Fin l → Fin b, (∏ j, A (I j) (J j)) * columnMinor hb U J := by
  classical
  let v := fun (i : Fin b) (j : Fin l) => U i (Fin.castLE hb j)
  let L := (Matrix.detRowAlternating (n := Fin l) (R := ℂ)).toMultilinearMap
  have he : (squarePad (A*U)).submatrix I (Fin.castLE hd) =
      fun i => ∑ m, A (I i) m • v m := by
    ext i j
    rw [submatrix_apply,padColumn hd hb]
    simp [Matrix.mul_apply,v,Finset.sum_apply]
  change L ((squarePad (A*U)).submatrix I (Fin.castLE hd)) = _
  rw [he,L.map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [L.map_smul_univ]
  rfl

variable {g : Fin k → ℕ}

theorem gridFlag (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    (A : Matrix (Fin d) (Fin b) ℂ) (U : CMatrix (Fin b)) :
    gridMatrix g A *ᵥ flagAmplitude (fitHeight g hb) U =
      flagAmplitude (fitHeight g hd) (squarePad (A * U)) := by
  classical
  funext I
  let f := fun (p : Fin k) (J : Fin (g p) → Fin b) =>
    (∏ j, A (I p j) (J j)) * columnMinor (hb p) U J
  symm
  calc
    _ = ∏ p, ∑ J, f p J :=
      Finset.prod_congr rfl (fun p _ => rectangularMinor (hd p) (hb p) A U (I p))
    _ = ∑ J : GridIndex g b, ∏ p, f p (J p) := Fintype.prod_sum f
    _ = _ := by
      change _ = ∑ J : GridIndex g b, gridMatrix g A I J * flagAmplitude (fitHeight g hb) U J
      apply Finset.sum_congr rfl
      intro J _
      simp only [f,Finset.prod_mul_distrib]
      rfl

theorem gridPreserves (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    (A : Matrix (Fin d) (Fin b) ℂ) {x : GridIndex g b → ℂ}
    (hx : x ∈ flagSpan (fitHeight g hb)) : gridMatrix g A *ᵥ x ∈ flagSpan (fitHeight g hd) := by
  unfold flagSpan at hx
  induction hx using Submodule.span_induction with
  | mem x he =>
    obtain ⟨U,rfl⟩ := he
    rw [gridFlag hd hb]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

end
end TrimmedKeyl487
