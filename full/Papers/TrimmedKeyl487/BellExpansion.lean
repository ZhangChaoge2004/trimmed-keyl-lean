import Papers.TrimmedKeyl487.PauliPair
import QIT.States.MaximallyEntangled

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

def bellFlip (b : Bool) : Fin 2 ≃ Fin 2 :=
  if b then Equiv.swap 0 1 else Equiv.refl _

def bellSign (b : Bool) (a : Fin 4) : ℝ :=
  if a = 2 then -outcomeSign b else if a = 3 then outcomeSign b else 1

theorem bellAbs (b : Bool) (a : Fin 4) : |bellSign b a| = 1 := by
  unfold bellSign
  split_ifs <;> simp [outcomeAbs]

theorem pairedEntry {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (e : I ≃ I) (i j : I × I) :
    (PureVector.maximallyEntangled e).state.matrix i j =
      if e i.1 = i.2 ∧ e j.1 = j.2 then (Fintype.card I : ℂ)⁻¹ else 0 := by
  have h : (Real.sqrt (Fintype.card I : ℝ) : ℂ)^2 = (Fintype.card I : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  rw [PureVector.maximallyEntangled_matrix,rankOneMatrix_apply,
    PureVector.maximallyEntangled_amp,PureVector.maximallyEntangled_amp]
  by_cases hi : e i.1 = i.2
  · by_cases hj : e j.1 = j.2
    · simp [hi,hj,← sq,h]
    · simp [hj]
  · simp [hi]

set_option maxHeartbeats 1300000 in
theorem bellExpansion (b : Bool) :
    (4:ℂ)⁻¹ • (∑ a : Fin 4, (bellSign b a : ℂ) •
      kronecker (pauliLetter a) (pauliLetter a)) =
      (PureVector.maximallyEntangled (bellFlip b)).state.matrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pairedEntry]
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.sum_apply,Fin.sum_univ_succ,bellSign,outcomeSign,Matrix.kronecker,
      Matrix.kroneckerMap_apply,pauliLetter,Matrix.one_apply,bellFlip,Equiv.swap_apply_def,
      Complex.I_mul_I]

end
end TrimmedKeyl487
