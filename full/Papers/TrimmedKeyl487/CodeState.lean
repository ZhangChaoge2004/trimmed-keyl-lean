import Papers.TrimmedKeyl487.CodeAmplitude

open Matrix QIT
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ} {a : ℝ}

def codeAmplitude (a : ℝ) (x : SignWord m s) : Matrix (Fin (s+m)) (Fin s) ℂ :=
  (rawAmplitude a x).submatrix finSumFinEquiv.symm (Equiv.refl _)

def codeState (a : ℝ) (x : SignWord m s) : CMatrix (Fin (s+m)) :=
  codeAmplitude a x * (codeAmplitude a x)ᴴ

theorem codeReindex (a : ℝ) (x : SignWord m s) :
    codeState a x = (rawAmplitude a x * (rawAmplitude a x)ᴴ).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [codeState,codeAmplitude,conjTranspose_submatrix,submatrix_mul_equiv]

theorem codeStateValid (hm : 0 < m) (hs : 0 < s) (ha : a^2 ≤ 1) (x : SignWord m s) :
    (codeState a x).PosSemidef ∧ (codeState a x).trace = 1 ∧ (codeState a x).rank ≤ s := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,?_,(rank_mul_le_left _ _).trans
    (rank_le_width (codeAmplitude a x))⟩
  rw [codeReindex,permutedTrace,trace_mul_comm,rawUnitTrace hm hs ha]

theorem codeRead (hs : 0 < s) (a : ℝ) (x y : SignWord m s) :
    (codeState a x * codeQuery y).trace =
      (↑(a * Real.sqrt (1-a^2)/(5*s) * ((signMat y)ᵀ * signMat x).trace):ℂ) := by
  rw [codeReindex,codeQuery,submatrix_mul_equiv,permutedTrace,rawRead hs]

end
end TrimmedKeyl487
