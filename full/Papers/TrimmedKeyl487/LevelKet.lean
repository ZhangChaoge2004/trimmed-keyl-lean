import Papers.TrimmedKeyl487.LevelVector
import Papers.TrimmedKeyl487.PurifiedBook

open Matrix QIT
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ} {ε : ℝ}

theorem splitAmplitude (a : ℝ) (x : SignWord m s) :
    matrixVec (codeAmplitude a x) =
      Real.sqrt (1-a^2) • referenceAmp + a • excitedAmp x := by
  funext ⟨u,j⟩
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := s) (n := m)).surjective u
  cases i with
  | inl i =>
    simp only [matrixVec,codeAmplitude,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Equiv.refl_apply,rawAmplitude,Matrix.smul_apply,stackWord,fromRows_apply_inl,
      Matrix.one_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,
      excitedLeft,mul_zero,add_zero,referenceAmp,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
    split <;> ring
  | inr i =>
    change matrixVec (codeAmplitude a x) (exciteCell (i,j)) =
      (↑(Real.sqrt (1-a^2))*referenceAmp (exciteCell (i,j)):ℂ) + a*excitedAmp x (exciteCell (i,j))
    rw [referenceZero,excitedRight,mul_zero,zero_add]
    simp only [matrixVec,codeAmplitude,Matrix.submatrix_apply,exciteCell,Equiv.symm_apply_apply,
      Equiv.refl_apply,rawAmplitude,Matrix.smul_apply,stackWord,fromRows_apply_inr,
      Complex.real_smul,Complex.ofReal_inv,excitedCoeff,complexMat,Matrix.map_apply]
    ring

theorem levelImage (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) :
    levelFrame m s *ᵥ levelAmp (64*ε) x = (codeKet hs hsm he hu x).amp :=
  (levelSplit _ _).trans (splitAmplitude _ _).symm

theorem levelUnit (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) : (rankOneMatrix (levelAmp (64*ε) x)).trace = 1 := by
  have ht := (codeKet hs hsm he hu x).trace_rankOne_eq_one
  rw [rankOneMatrix_trace,dotProduct_comm] at ht ⊢
  change star (levelAmp (64*ε) x) ⬝ᵥ levelAmp (64*ε) x = 1
  rw [← frameDot (levelFrameIso m hs),levelImage hs hsm he hu]
  exact ht

def levelKet (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) : PureVector (Level m s) where
  amp := levelAmp (64*ε) x
  trace_rankOne_eq_one := levelUnit hs hsm he hu x

end
end TrimmedKeyl487
