import Papers.TrimmedKeyl487.OffBlock
import Papers.TrimmedKeyl487.CodePacking

open Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

theorem complexGramTrace (X Y : Matrix (Fin m) (Fin s) ℝ) :
    ((complexMat X)ᴴ * complexMat Y).trace = ↑(Xᵀ * Y).trace := by
  simp only [complexMat,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    transpose_apply,Matrix.map_apply,Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,
    Complex.conj_ofReal]

def codeBlock (x : SignWord m s) : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) ℂ :=
  (1/10:ℝ) • offBlock (complexMat (signMat x))

theorem codeBlockProperties (hm : 0 < m) (x : SignWord m s) :
    (codeBlock x).IsHermitian ∧ (codeBlock x).trace = 0 ∧
    ‖codeBlock x‖ = ‖signMat x‖/10 ∧
    (codeBlock x * codeBlock x).trace = ((2*(s:ℝ)/100:ℝ):ℂ) := by
  unfold codeBlock
  refine ⟨?_,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_smul,star_trivial,(offHermitian _).eq]
  · rw [trace_smul,offTrace,smul_zero]
  · rw [norm_smul,offNorm,complexMatNorm,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  · rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,offSquareTrace,
      complexGramTrace,signSelf hm]
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring

end
end TrimmedKeyl487
