import Papers.TrimmedKeyl487.PlaneRead
import Papers.TrimmedKeyl487.ClipQuery
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}

theorem projectionTraceRank (he : P*P = P) : P.trace = (P.rank:ℂ) := by
  have hi : IsIdempotentElem P.toLin' := by
    have hm := congrArg Matrix.toLin' he
    rw [Matrix.toLin'_mul] at hm
    exact hm
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range P.toLin' hi).trace

theorem projectionPlane (ha : P.IsHermitian) (he : P*P = P) :
    isPlane k P ↔ P.rank = k := by
  simp only [isPlane,ha,he,true_and,projectionTraceRank he,Complex.natCast_re,Nat.cast_inj]

theorem projectionNorm (hp : isPlane k P) : ‖P‖ ≤ 1 := by
  have ha := posSemidef_conjTranspose_mul_self P
  rw [hp.1.eq,hp.2.1] at ha
  have hb := posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hp.1.eq,
    show (1-P)*(1-P) = 1-P from (show IsIdempotentElem P from hp.2.1).one_sub] at hb
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg P ha.nonneg).mpr (sub_nonneg.mp hb.nonneg)

theorem projectionCentered [NeZero d] (hp : isPlane k P) :
    let B := P - (P.trace/(d:ℂ)) • (1 : CMatrix (Fin d))
    (Bᴴ*B).trace.re = (k:ℝ)*(1-k/(d:ℝ)) := by
  dsimp only
  rw [centeredSquare hp.1,hp.2.1,hp.2.2]
  ring

end
end TrimmedKeyl487
