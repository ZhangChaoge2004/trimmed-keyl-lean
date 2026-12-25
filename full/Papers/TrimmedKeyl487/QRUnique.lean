import Papers.TrimmedKeyl487.QRPhase

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}
variable {Q R V S : CMatrix (Fin d)}

theorem qrUnique (h : qrForm A Q R) (g : qrForm A V S) : Q = V ∧ R = S := by
  have hu : Q * Qᴴ = 1 := (Unitary.mem_iff.mp h.1).2
  have he := congrArg (fun M : CMatrix (Fin d) => Q * M) (qrTransitionOne h g)
  change Q*(Qᴴ*V) = Q*1 at he
  rw [← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_one] at he
  have hf := qrTransition h g
  rw [qrTransitionOne h g,Matrix.one_mul] at hf
  exact ⟨he.symm,hf.symm⟩

theorem qrOnUnitary (hu : Q ∈ unitary (CMatrix (Fin d))) :
    qrQ Q = Q ∧ qrR Q = 1 := by
  have hi : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr
    (Matrix.isUnit_det_of_left_inverse (Unitary.mem_iff.mp hu).1)
  refine qrUnique (qrFactorization hi) ⟨hu,?_,?_,Matrix.mul_one _⟩
  · exact fun i j h => one_apply_ne (show j < i from h).ne'
  · exact fun i => ⟨1,zero_lt_one,by simp⟩

end
end TrimmedKeyl487
