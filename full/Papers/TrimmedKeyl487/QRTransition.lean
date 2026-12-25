import Papers.TrimmedKeyl487.QRFactorization

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}
variable {Q R V S : CMatrix (Fin d)}

theorem qrDetUnit (h : qrForm A Q R) : IsUnit R.det := by
  rw [Matrix.det_of_isUpperTriangular h.2.1,isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  obtain ⟨r,hr,he⟩ := h.2.2.1 i
  exact he.symm ▸ Complex.ofReal_ne_zero.mpr hr.ne'

theorem qrTransition (h : qrForm A Q R) (g : qrForm A V S) :
    (Qᴴ * V) * S = R := by
  have he : Qᴴ * Q = 1 := (Unitary.mem_iff.mp h.1).1
  rw [Matrix.mul_assoc,g.2.2.2,← h.2.2.2,← Matrix.mul_assoc,he,Matrix.one_mul]

theorem qrTransitionUpper (h : qrForm A Q R) (g : qrForm A V S) :
    (Qᴴ * V).IsUpperTriangular := by
  have hs := qrDetUnit g
  let : Invertible S := (Matrix.isUnit_iff_isUnit_det S).mpr hs |>.invertible
  rw [← Matrix.mul_nonsing_inv_cancel_right S (Qᴴ * V) hs,qrTransition h g]
  exact h.2.1.mul (Matrix.blockTriangular_inv_of_blockTriangular g.2.1)

theorem qrTransitionDiag (h : qrForm A Q R) (g : qrForm A V S) (i : Fin d) :
    (Qᴴ * V) i i * S i i = R i i := by
  have he := congrArg (fun T : CMatrix (Fin d) => T i i) (qrTransition h g)
  change ((Qᴴ * V)*S) i i = R i i at he
  rw [Matrix.mul_apply,Finset.sum_eq_single i] at he
  · exact he
  · intro j _ hj
    rcases hj.lt_or_gt with hj|hj
    · rw [qrTransitionUpper h g hj,zero_mul]
    · rw [g.2.1 hj,mul_zero]
  · simp

end
end TrimmedKeyl487
