import Papers.TrimmedKeyl487.AlternatingProj
import Papers.TrimmedKeyl487.Representation

open QIT QIT.TensorPower Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d n h : ℕ}

def diagState (p : Fin d → ℝ) : CMatrix (Fin d) := diagonal fun i => (p i : ℂ)

theorem diagonalCopies (h : ℕ) (p : Fin d → ℝ) :
    tensorPowMatrixPi (diagState p) h =
      diagonal fun I : Fin h → Fin d => ((∏ i, p (I i) : ℝ) : ℂ) := by
  ext I J
  rw [tensorPowMatrixPi_apply,diagonal_apply]
  split
  · subst J
    simp [diagState]
  · rename_i hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagState,hi])

theorem alternatingTrace (h : ℕ) {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) :
    (alternatingProj d h * tensorPowMatrixPi (diagState p) h).trace.re ≤ (h.factorial : ℝ)⁻¹ := by
  rw [diagonalCopies,Matrix.trace,Complex.re_sum]
  simp only [diag_apply,mul_diagonal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ ∑ I : Fin h → Fin d, (h.factorial : ℝ)⁻¹ * ∏ i, p (I i) :=
      Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (alternatingDiag I)
        (Finset.prod_nonneg (fun _ _ => hp _))
    _ = _ := by
      rw [← Finset.mul_sum,← Fintype.prod_sum (fun _ : Fin h => p)]
      simp [ht]

theorem diagPositive {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) : (diagState p).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hp i,rfl⟩)

theorem spectralWeights {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ (m : ℕ) (a : Diagram d m), (repAction a ρ).trace = (repAction a (diagState p)).trace := by
  let H := hp.isHermitian
  let U := H.eigenvectorUnitary
  let p := H.eigenvalues
  refine ⟨p,fun i => hp.eigenvalues_nonneg i,?_,?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← ht,H.trace_eq_sum_eigenvalues]
    rfl
  · intro m a
    have hs : ρ = U.val * diagState p * U.valᴴ := H.spectral_theorem
    have hu : U.valᴴ * U.val = 1 := (Unitary.mem_iff.mp U.property).1
    rw [hs,repAction,modelMul,modelMul,trace_mul_cycle,← modelMul,hu,modelOne,Matrix.one_mul]

end
end TrimmedKeyl487
