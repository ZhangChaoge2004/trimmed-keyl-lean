import Papers.TrimmedKeyl487.ShareNorm

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

def planeDraw (J : Matrix (Fin d) (Fin b) ℂ) (W : Rotation b) : CMatrix (Fin d) :=
  J * firstFlag W * Jᴴ

omit [NeZero d] in
theorem planeDrawContinuous (J : Matrix (Fin d) (Fin b) ℂ) : Continuous (planeDraw J) :=
  (continuous_const.matrix_mul (outerContinuous _)).matrix_mul continuous_const

omit [NeZero d] in
theorem planeDrawAsFrame (J : Matrix (Fin d) (Fin b) ℂ) (W : Rotation b) :
    planeDraw J W =
      (J * randomFrame (show 1 ≤ b from Nat.pos_of_ne_zero (NeZero.ne _)) W) *
      (J * randomFrame (show 1 ≤ b from Nat.pos_of_ne_zero (NeZero.ne _)) W)ᴴ := by
  rw [planeDraw,firstFlag,randomProjector,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [NeZero d] in
theorem planeDrawRank (hj : Jᴴ * J = 1) (W : Rotation b) :
    isPlane 1 (planeDraw J W) := by
  rw [planeDrawAsFrame]
  exact isoPlane (nestedIso hj (randomFrameIso _ _))

omit [NeZero d] in
theorem planeDrawInside (hj : Jᴴ * J = 1) (W : Rotation b) :
    (J * Jᴴ) * planeDraw J W = planeDraw J W := by
  rw [planeDraw,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one]

end
end TrimmedKeyl487
