import Papers.TrimmedKeyl487.PlanePower
import Papers.TrimmedKeyl487.TopHaar

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

def drawDensity (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) (W : Rotation b) (U : Rotation d) :=
  (sectorDim (rowLabel d n) d : ℝ) * (flagShare (planeDraw J W) U)^n

def planeDensity (n b : ℕ) (P : CMatrix (Fin d)) (U : Rotation d) :=
  ((sectorDim (rowLabel d n) d : ℝ) / sectorDim (rowLabel d n) b) * (flagShare P U)^n

theorem drawDensityMeas (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) :
    Measurable (Function.uncurry (drawDensity n J)) := by
  have h : Measurable (fun x : Rotation b × Rotation d =>
      planeDraw J x.1 * firstFlag x.2) :=
    measurableCProduct ((planeDrawContinuous J).measurable.comp measurable_fst)
      ((outerContinuous _).measurable.comp measurable_snd)
  have ht : Measurable (fun M : CMatrix (Fin d) => M.trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable
  exact measurable_const.mul ((ht.comp h).pow_const n)

theorem drawDensityFixed (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) (U : Rotation d) :
    Continuous (fun W => drawDensity n J W U) := by
  have h : Continuous (fun W => planeDraw J W * firstFlag U) :=
    (planeDrawContinuous J).matrix_mul continuous_const
  exact continuous_const.mul ((Complex.continuous_re.comp h.matrix_trace).pow _)

theorem drawDensityNonneg (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b) (U : Rotation d) :
    0 ≤ drawDensity n J W U :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (shareRange (planeDrawRank hj W) U).1 _)

end
end TrimmedKeyl487
