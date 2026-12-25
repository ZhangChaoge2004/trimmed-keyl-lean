import Papers.TrimmedKeyl487.UnitFlag
import Mathlib.Analysis.Matrix.Order

open QIT Matrix
open scoped ComplexOrder Kronecker MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {d h : ℕ}

/-- 有序首列坐标上的交替投影，含空列。 -/
def alternatingProj (d h : ℕ) : CMatrix (Fin h → Fin d) :=
  fun I J => ((h.factorial : ℂ)⁻¹) * ((1 : CMatrix (Fin d)).submatrix I J).det

theorem alternatingProjStar (d h : ℕ) :
    (alternatingProj d h)ᴴ = alternatingProj d h := by
  ext I J
  rw [conjTranspose_apply,alternatingProj,star_mul,← det_conjTranspose,
    conjTranspose_submatrix,conjTranspose_one,star_inv₀,star_natCast,mul_comm]
  rfl

theorem permDelta (I J : Fin h → Fin d) :
    (∏ i, (1 : CMatrix (Fin d)) (I i) (J i)) = if J = I then 1 else 0 := by
  classical
  by_cases he : J = I
  · subst J
    simp
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm])

theorem alternatingProjApplies (X : CMatrix (Fin d)) (B : Fin h → Fin d) :
    alternatingProj d h *ᵥ (fun I => (X.submatrix I B).det) =
      fun I => (X.submatrix I B).det := by
  classical
  funext I
  let s (π : Equiv.Perm (Fin h)) := ((π.sign : ℤ) : ℂ)
  have hd (J : Fin h → Fin d) :
      ((1 : CMatrix (Fin d)).submatrix I J).det =
        ∑ π : Equiv.Perm (Fin h), s π * if J = I ∘ π then 1 else 0 := by
    rw [det_apply']
    apply Finset.sum_congr rfl
    intro π _
    exact congrArg (s π * ·) (permDelta (I ∘ π) J)
  have he (π : Equiv.Perm (Fin h)) :
      s π * (X.submatrix (I ∘ π) B).det = (X.submatrix I B).det := by
    have hm : X.submatrix (I ∘ π) B = (X.submatrix I B).submatrix π id := rfl
    rw [hm,det_permute]
    rcases Int.units_eq_one_or π.sign with hπ|hπ <;> simp [s,hπ]
  simp only [mulVec,dotProduct,alternatingProj,hd,mul_assoc,← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero h) _

theorem alternatingProjIdem (d h : ℕ) :
    alternatingProj d h * alternatingProj d h = alternatingProj d h := by
  ext I J
  have he := congrFun (alternatingProjApplies (1 : CMatrix (Fin d)) J) I
  change ∑ K, alternatingProj d h I K * ((1 : CMatrix (Fin d)).submatrix K J).det =
    ((1 : CMatrix (Fin d)).submatrix I J).det at he
  rw [Matrix.mul_apply]
  change ∑ K, alternatingProj d h I K * ((h.factorial : ℂ)⁻¹ *
    ((1 : CMatrix (Fin d)).submatrix K J).det) = (h.factorial : ℂ)⁻¹ *
      ((1 : CMatrix (Fin d)).submatrix I J).det
  simp_rw [mul_left_comm (alternatingProj d h I _) (h.factorial : ℂ)⁻¹]
  rw [← Finset.mul_sum,he]

theorem alternatingDiag (I : Fin h → Fin d) :
    (alternatingProj d h I I).re ≤ (h.factorial : ℝ)⁻¹ := by
  unfold alternatingProj
  by_cases hi : Function.Injective I
  · have he : (1 : CMatrix (Fin d)).submatrix I I = 1 := by
      ext i j
      simp [one_apply,hi.eq_iff]
    rw [he,det_one,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
    have he : ((1 : CMatrix (Fin d)).submatrix I I).det = 0 :=
      det_zero_of_row_eq hne (by funext u; simp only [Matrix.submatrix_apply]; rw [hij])
    rw [he,mul_zero,Complex.zero_re]
    positivity

end
end TrimmedKeyl487
