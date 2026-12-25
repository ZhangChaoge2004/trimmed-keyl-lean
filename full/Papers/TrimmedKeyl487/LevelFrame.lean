import Papers.TrimmedKeyl487.CodeState

open Matrix QIT
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

abbrev ExcitedIndex (m s : ℕ) := Fin m × Fin s
abbrev Level (m s : ℕ) := Option (ExcitedIndex m s)
abbrev BookSpace (m s : ℕ) := Fin (s+m) × Fin s

def exciteCell (p : ExcitedIndex m s) : BookSpace m s :=
  (finSumFinEquiv (Sum.inr p.1),p.2)

theorem exciteCellInj : Function.Injective (exciteCell (m := m) (s := s)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [exciteCell] using h

def referenceAmp (z : BookSpace m s) : ℂ :=
  if z.1 = finSumFinEquiv (Sum.inl z.2) then (Real.sqrt s : ℂ)⁻¹ else 0

theorem referenceZero (p : ExcitedIndex m s) : referenceAmp (exciteCell p) = 0 := by
  have h : finSumFinEquiv (Sum.inr p.1) ≠ finSumFinEquiv (Sum.inl p.2) :=
    finSumFinEquiv.injective.ne (by simp)
  exact ite_eq_right h

theorem referenceUnit (m : ℕ) (hs : 0 < s) :
    (∑ z : BookSpace m s, star (referenceAmp z) * referenceAmp z) = 1 := by
  rw [Fintype.sum_prod_type_right]
  have h : (Real.sqrt s : ℂ)^2 = (s:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have he (j : Fin s) : (∑ i : Fin (s+m), star (referenceAmp (i,j)) *
      referenceAmp (i,j)) = (s:ℂ)⁻¹ := by
    rw [Finset.sum_eq_single_of_mem (finSumFinEquiv (Sum.inl j)) (Finset.mem_univ _)]
    · simp only [referenceAmp,ite_true,Complex.star_def,map_inv₀,Complex.conj_ofReal,
        ← sq,inv_pow,h]
    · intro i _ hi
      simp only [referenceAmp,hi,↓reduceIte,mul_zero]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne')

def levelFrame (m s : ℕ) : Matrix (BookSpace m s) (Level m s) ℂ :=
  fun z i => match i with
    | none => referenceAmp z
    | some p => if z = exciteCell p then 1 else 0

theorem levelFrameIso (m : ℕ) (hs : 0 < s) :
    (levelFrame m s)ᴴ * levelFrame m s = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  cases i <;> cases j
  · exact referenceUnit m hs
  · simp [levelFrame,conjTranspose_apply,mul_ite,referenceZero]
  · simp [levelFrame,conjTranspose_apply,ite_mul,referenceZero]
  · simp [levelFrame,conjTranspose_apply,exciteCellInj.eq_iff,eq_comm]

end
end TrimmedKeyl487
