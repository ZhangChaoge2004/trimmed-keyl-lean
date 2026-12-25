import Papers.TrimmedKeyl487.ExcitedVector

open Matrix QIT
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

theorem frameDot {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {V : Matrix I J ℂ} (hv : Vᴴ * V = 1) (x y : J → ℂ) :
    star (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hv,one_mulVec]

def excitedAmp (x : SignWord m s) := excitedFrame m s *ᵥ excitedCoeff x

theorem excitedOrthogonal (x : SignWord m s) :
    star (referenceAmp (m := m) (s := s)) ⬝ᵥ excitedAmp x = 0 := by
  have h : star (referenceAmp (m := m) (s := s)) ᵥ* excitedFrame m s = 0 := by
    ext i
    simp [excitedFrame,Matrix.submatrix_apply,levelFrame,vecMul,dotProduct,
      mul_ite,referenceZero]
  rw [excitedAmp,dotProduct_mulVec,h,zero_dotProduct]

theorem excitedNorm (hm : 0 < m) (hs : 0 < s) (x : SignWord m s) :
    star (excitedAmp x) ⬝ᵥ excitedAmp x = 1 := by
  rw [excitedAmp,frameDot (excitedFrameIso m hs)]
  exact excitedUnit hm hs x

theorem excitedLeft (x : SignWord m s) (i j : Fin s) :
    excitedAmp x (finSumFinEquiv (Sum.inl i),j) = 0 := by
  have h (p : ExcitedIndex m s) :
      (finSumFinEquiv (Sum.inl i),j) ≠ exciteCell p :=
    fun he => Sum.inl_ne_inr (finSumFinEquiv.injective (congrArg Prod.fst he))
  simp only [excitedAmp,excitedFrame,Matrix.mulVec,Matrix.submatrix_apply,Equiv.refl_apply,
    dotProduct,levelFrame,h,↓reduceIte,zero_mul,Finset.sum_const_zero]

theorem excitedRight (x : SignWord m s) (p : ExcitedIndex m s) :
    excitedAmp x (exciteCell p) = excitedCoeff x p := by
  simp [excitedAmp,excitedFrame,levelFrame,Matrix.mulVec,dotProduct,exciteCellInj.eq_iff,ite_mul]

def levelAmp (a : ℝ) (x : SignWord m s) : Level m s → ℂ
  | none => Real.sqrt (1-a^2)
  | some p => a * excitedCoeff x p

theorem levelSplit (a : ℝ) (x : SignWord m s) :
    levelFrame m s *ᵥ levelAmp a x =
      Real.sqrt (1-a^2) • referenceAmp + a • excitedAmp x := by
  funext z
  simp only [excitedAmp,excitedFrame,Matrix.mulVec,dotProduct,Fintype.sum_option,
    Matrix.submatrix_apply,Equiv.refl_apply,levelFrame,levelAmp,Pi.add_apply,
    Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end
end TrimmedKeyl487
