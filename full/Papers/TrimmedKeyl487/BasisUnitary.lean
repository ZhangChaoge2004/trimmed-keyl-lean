import Papers.TrimmedKeyl487.CartanUnique

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section

theorem basisUnitary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {J L : Matrix ι κ ℂ} (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (he : J * Jᴴ = L * Lᴴ) :
    ∃! Q : unitary (CMatrix κ), L = J * Q.val := by
  have h : J * (Jᴴ * L) = L := by rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,hl,Matrix.mul_one]
  have hi : (Jᴴ * L)ᴴ * (Jᴴ * L) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,h,hl]
  refine ⟨⟨Jᴴ * L,hi,_root_.mul_eq_one_comm.mp hi⟩,h.symm,?_⟩
  intro Q hq
  apply Subtype.ext
  change Q.val = Jᴴ * L
  rw [hq,← Matrix.mul_assoc,hj,Matrix.one_mul]

end
end TrimmedKeyl487
