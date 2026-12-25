import Papers.TrimmedKeyl487.QRTransition

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}
variable {Q R V S : CMatrix (Fin d)}

theorem qrPhase (h : qrForm A Q R) (g : qrForm A V S) (i : Fin d) :
    (Qᴴ * V) i i = 1 := by
  obtain ⟨r,hr,her⟩ := h.2.2.1 i
  obtain ⟨s,hs,hes⟩ := g.2.2.1 i
  have he := qrTransitionDiag h g i
  have hf := qrTransitionDiag g h i
  have hc : Vᴴ * Q = (Qᴴ * V)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [her,hes] at he
  rw [hc,conjTranspose_apply,her,hes] at hf
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.re hf
  simp [Complex.mul_re] at hx hy
  have hu : ((Qᴴ * V) i i).re = 1 := by
    apply mul_right_cancel₀ (show r+s ≠ 0 by positivity)
    linarith only [hx,hy]
  have heq : r = s := by rw [hu,one_mul] at hx; exact hx.symm
  rw [heq] at he
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (he.trans (one_mul _).symm)

theorem qrTransitionOne (h : qrForm A Q R) (g : qrForm A V S) : Qᴴ * V = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij|hij|hij
  · have he : (Vᴴ*Q) j i = 0 := qrTransitionUpper g h hij
    have hc : Qᴴ * V = (Vᴴ * Q)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [hc,conjTranspose_apply,he,star_zero,one_apply_ne hij.ne]
  · subst j; rw [qrPhase h g,one_apply_eq]
  · rw [qrTransitionUpper h g hij,one_apply_ne hij.ne']

end
end TrimmedKeyl487
