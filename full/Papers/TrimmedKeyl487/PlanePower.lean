import Papers.TrimmedKeyl487.PlaneDrawAverage
import Papers.TrimmedKeyl487.PureRecord

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem rowPowerScore (n : ℕ) {P : CMatrix (Fin d)} (hp : P.IsHermitian) (U : Rotation d) :
    (flagShare P U)^n =
      planeScore (rowLabel d n) (repAction (rowLabel d n) (firstFlag U)) P := by
  rw [planeScore,trace_mul_comm]
  exact (rowSandwich n hp (firstFlagPlane U)).symm

theorem planePower (n : ℕ) (hj : Jᴴ * J = 1) (U : Rotation d) :
    (∫ W, (flagShare (planeDraw J W) U)^n ∂rotations b) =
      (sectorDim (rowLabel d n) b : ℝ)⁻¹ * (flagShare (J * Jᴴ) U)^n := by
  have hi : Integrable (fun W => repAction (rowLabel d n) (planeDraw J W)) (rotations b) :=
    ((repContinuous _).comp (planeDrawContinuous J)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [fun W => rowPowerScore n (planeDrawRank hj W).1 U,
    rowPowerScore n (isoPlane hj).1 U,planeScore]
  rw [integralPairRe hi,planeDrawAverage,pairReScale,(rowMultiplicity d n).2,Nat.cast_one,one_div]

end
end TrimmedKeyl487
