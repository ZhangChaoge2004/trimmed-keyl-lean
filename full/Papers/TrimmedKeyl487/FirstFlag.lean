import Papers.TrimmedKeyl487.PlaneFrame
import Papers.TrimmedKeyl487.FrameLikelihood

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d]

def firstFlag (U : Rotation d) : CMatrix (Fin d) :=
  randomProjector (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne _)) U

theorem firstFlagPlane (U : Rotation d) : isPlane 1 (firstFlag U) := randomPlane _ _

theorem firstFlagTrace (U : Rotation d) : (firstFlag U).trace = 1 := by
  have hp := firstFlagPlane U
  rw [projectionTraceRank hp.2.1,(projectionPlane hp.1 hp.2.1).mp hp,Nat.cast_one]

theorem firstFlagEntry (U : Rotation d) (i j : Fin d) :
    firstFlag U i j = U.val i 0 * star (U.val j 0) := by
  simp [firstFlag,randomProjector,randomFrame,frame,Matrix.mul_apply]
  rfl

def flagShare (P : CMatrix (Fin d)) (U : Rotation d) := (P * firstFlag U).trace.re

theorem shareContinuous (P : CMatrix (Fin d)) : Continuous (flagShare P) :=
  (pairRe P).continuous_of_finiteDimensional.comp (outerContinuous _)

theorem shareComplement (P : CMatrix (Fin d)) (U : Rotation d) :
    flagShare (1-P) U = 1 - flagShare P U := by
  rw [flagShare,Matrix.sub_mul,Matrix.one_mul,trace_sub,firstFlagTrace,Complex.sub_re,Complex.one_re]
  rfl

theorem shareRange (hp : isPlane b P) (U : Rotation d) :
    flagShare P U ∈ Set.Icc (0:ℝ) 1 := by
  have h (Q : CMatrix (Fin d)) (hq : Q.PosSemidef) : 0 ≤ flagShare Q U :=
    (Complex.nonneg_iff.mp (positivePair hq (planePSD (firstFlagPlane U)))).1
  have hc := h _ (planePSD (projectionComplement hp))
  rw [shareComplement] at hc
  exact ⟨h _ (planePSD hp),sub_nonneg.mp hc⟩

end
end TrimmedKeyl487
