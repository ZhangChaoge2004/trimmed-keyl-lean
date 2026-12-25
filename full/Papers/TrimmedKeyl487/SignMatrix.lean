import Papers.TrimmedKeyl487.SignTail
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

abbrev SignWord (m s : ℕ) := Fin m × Fin s → Bool
variable {m s : ℕ}

def signMat (x : SignWord m s) : Matrix (Fin m) (Fin s) ℝ :=
  fun i j => signBit (x (i,j)) / Real.sqrt m

theorem signEntry (x : SignWord m s) (i : Fin m) (j : Fin s) :
    (signMat x i j = 1/Real.sqrt m ∨ signMat x i j = -(1/Real.sqrt m)) ∧
    (signMat x i j)^2 = 1/(m:ℝ) := by
  unfold signMat
  constructor
  · cases h : x (i,j) <;> simp [signBit,neg_div]
  · rw [div_pow,signBitSquare,Real.sq_sqrt (by positivity)]

theorem signTrace (x y : SignWord m s) :
    ( (signMat x)ᵀ * signMat y ).trace =
      (∑ i, signBit (x i) * signBit (y i)) / (m:ℝ) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,signMat,
    Fintype.sum_prod_type,div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg m)]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem signSelf (hm : 0 < m) (x : SignWord m s) :
    ((signMat x)ᵀ * signMat x).trace = (s:ℝ) := by
  rw [signTrace]
  simp only [← sq,signBitSquare,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul]
  field_simp

theorem signTraceTail (hm : 0 < m) (hs : 0 < s) (x : SignWord m s) :
    finiteChance (fun y => (1/2:ℝ) < ((signMat x)ᵀ * signMat y).trace / (s:ℝ)) ≤
      Real.exp (-(↑(m*s):ℝ)/8) := by
  have h := signAgreement x
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  refine (chanceMono ?_).trans h
  intro y hy
  rw [signTrace,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at hy
  push_cast
  linarith only [hy]

end
end TrimmedKeyl487
