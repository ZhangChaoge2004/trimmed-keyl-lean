import Papers.TrimmedKeyl487.StackWord

open Matrix QIT
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ} {a : ℝ}

def rawAmplitude (a : ℝ) (x : SignWord m s) : Matrix (Fin s ⊕ Fin m) (Fin s) ℂ :=
  (Real.sqrt s)⁻¹ • stackWord x (Real.sqrt (1-a^2)) a

theorem rawUnitTrace (hm : 0 < m) (hs : 0 < s) (ha : a^2 ≤ 1) (x : SignWord m s) :
    ((rawAmplitude a x)ᴴ * rawAmplitude a x).trace = 1 := by
  rw [rawAmplitude,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,stackTrace hm,Real.sq_sqrt (sub_nonneg.mpr ha),sub_add_cancel,one_mul,
    smul_smul,← mul_inv,← sq,Real.sq_sqrt (by positivity),Complex.real_smul,
    ← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one]

theorem rawRead (hs : 0 < s) (a : ℝ) (x y : SignWord m s) :
    ((rawAmplitude a x * (rawAmplitude a x)ᴴ) * codeBlock y).trace =
      (↑(a * Real.sqrt (1-a^2)/(5*s) * ((signMat y)ᵀ * signMat x).trace):ℂ) := by
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,rawAmplitude,
    conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,stackRead,smul_smul,← mul_inv,← sq,Real.sq_sqrt (by positivity),
    Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  field_simp

end
end TrimmedKeyl487
