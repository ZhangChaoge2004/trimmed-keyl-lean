import Papers.TrimmedKeyl487.Frame
import Mathlib.Analysis.CStarAlgebra.Matrix

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d m : ℕ} (h : m ≤ d)

def zeroPad (A : CMatrix (Fin m)) := frame h * A * (frame h)ᴴ

theorem zeroPadContinuous : Continuous (zeroPad h) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem zeroPadBlock (A : CMatrix (Fin m)) (i j : Fin m) :
    zeroPad h A (Fin.castLE h i) (Fin.castLE h j) = A i j := by
  simp [zeroPad,Matrix.mul_apply,frame]

theorem zeroPadOff (A : CMatrix (Fin m)) (i j : Fin d) (hout : m ≤ i.val ∨ m ≤ j.val) :
    zeroPad h A i j = 0 := by
  rcases hout with hi|hj
  · have he (k : Fin m) : i ≠ Fin.castLE h k := fun e =>
      not_le.mpr k.isLt (by rw [e] at hi; exact hi)
    simp [zeroPad,Matrix.mul_apply,frame,he]
  · have he (k : Fin m) : j ≠ Fin.castLE h k := fun e =>
      not_le.mpr k.isLt (by rw [e] at hj; exact hj)
    simp [zeroPad,Matrix.mul_apply,frame,he]

theorem zeroPadRestore (A : CMatrix (Fin m)) :
    (frame h)ᴴ * zeroPad h A * frame h = A := by
  rw [zeroPad,← Matrix.mul_assoc,← Matrix.mul_assoc,frameIso,Matrix.one_mul,
    Matrix.mul_assoc,frameIso,Matrix.mul_one]

theorem zeroPadMul (A B : CMatrix (Fin m)) :
    zeroPad h A * zeroPad h B = zeroPad h (A * B) := by
  unfold zeroPad
  rw [Matrix.mul_assoc (frame h * A),← Matrix.mul_assoc (frame h)ᴴ,
    ← Matrix.mul_assoc (frame h)ᴴ,frameIso,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem zeroPadTrace (A : CMatrix (Fin m)) :
    (zeroPad h A).trace = A.trace := by
  rw [zeroPad,trace_mul_comm,← Matrix.mul_assoc,frameIso,Matrix.one_mul]

theorem zeroPadRank (A : CMatrix (Fin m)) : (zeroPad h A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      _ = ((frame h)ᴴ * zeroPad h A * frame h).rank := by rw [zeroPadRestore]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem zeroPadPositive {A : CMatrix (Fin m)} (ha : A.PosSemidef) :
    (zeroPad h A).PosSemidef := ha.mul_mul_conjTranspose_same _

theorem zeroPadStar {A : CMatrix (Fin m)} (ha : A.IsHermitian) :
    (zeroPad h A).IsHermitian := by
  rw [IsHermitian,zeroPad,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    ha.eq,Matrix.mul_assoc]

theorem frameNorm [NeZero m] : ‖frame h‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (frame h)
  rw [frameIso,norm_one] at he
  nlinarith [norm_nonneg (frame h)]

theorem zeroPadNorm [NeZero m] (A : CMatrix (Fin m)) : ‖zeroPad h A‖ = ‖A‖ := by
  have he := Matrix.l2_opNorm_conjTranspose (frame h)
  rw [frameNorm] at he
  apply le_antisymm
  · calc
      _ ≤ ‖frame h * A‖ * ‖(frame h)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by simpa only [he,mul_one,frameNorm,one_mul] using Matrix.l2_opNorm_mul (frame h) A
  · calc
      _ = ‖(frame h)ᴴ * zeroPad h A * frame h‖ := by rw [zeroPadRestore]
      _ ≤ ‖(frame h)ᴴ * zeroPad h A‖ * ‖frame h‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by simpa only [frameNorm,he,mul_one,one_mul] using Matrix.l2_opNorm_mul (frame h)ᴴ (zeroPad h A)

end
end TrimmedKeyl487
