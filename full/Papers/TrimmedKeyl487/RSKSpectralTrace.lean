import Papers.TrimmedKeyl487.RSKTraceIdentity
import Mathlib.LinearAlgebra.Matrix.Permutation

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskTraceSimilar (a : Diagram d n) (U X V : CMatrix (Fin d)) (hu : V * U = 1) :
    (repAction a (U * X * V)).trace = (repAction a X).trace := by
  rw [repAction,modelMul,modelMul,trace_mul_cycle,← modelMul,hu,modelOne,Matrix.one_mul]

theorem rskSpectralTrace {ρ : CMatrix (Fin d)} (h : ρ.IsHermitian) (a : Diagram d n) :
    (repAction a ρ).trace = (repAction a (diagState h.eigenvalues)).trace := by
  let U := h.eigenvectorUnitary
  have hs : ρ = U.val * diagState h.eigenvalues * U.valᴴ := h.spectral_theorem
  conv_lhs => rw [hs]
  exact rskTraceSimilar a _ _ _ (Unitary.mem_iff.mp U.property).1

theorem rskPermTrace (a : Diagram d n) (p : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    (repAction a (diagState (p ∘ σ))).trace = (repAction a (diagState p)).trace := by
  have hu : (σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
  have hd : diagState (p ∘ σ) = σ.permMatrix ℂ * diagState p * (σ⁻¹).permMatrix ℂ := by
    ext i j
    simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv,
      diagState,diagonal_apply,show Equiv.symm (σ⁻¹ : Equiv.Perm (Fin d)) = σ from rfl]
  rw [hd]
  exact rskTraceSimilar a _ _ _ hu

theorem rskSpectrumSum {ρ : CMatrix (Fin d)} (h : ρ.IsHermitian) (ht : ρ.trace = 1) :
    ∑ i, h.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← ht,h.trace_eq_sum_eigenvalues]
  rfl

end TrimmedKeyl487
