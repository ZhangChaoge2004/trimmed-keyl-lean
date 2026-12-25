import Papers.TrimmedKeyl487.SquareBlocks

open QIT Matrix MeasureTheory
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n b : ℕ} (a : Diagram d n) (E : CMatrix (RepIndex a))

def squareEffect (s : SquareCopies a) :=
  (squareBlock a s)ᴴ * (E ⊗ₖ E) * squareBlock a s

theorem squareEffectPositive (he : E.PosSemidef) (s : SquareCopies a) :
    (squareEffect a E s).PosSemidef :=
  (he.kronecker he).conjTranspose_mul_mul_same _

theorem squareScoreSum (X : CMatrix (Fin d)) :
    (E * repAction a X).trace ^ 2 =
      ∑ s : SquareCopies a, (squareEffect a E s * repAction s.1 X).trace := by
  rw [squareTrace,squareDecomposition,Matrix.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.mul_assoc (E ⊗ₖ E),trace_mul_comm _ (squareBlock a s)ᴴ,squareEffect]
  simp only [Matrix.mul_assoc]

theorem squareWeightSum :
    ∑ s : SquareCopies a, (squareEffect a E s).trace = E.trace ^ 2 := by
  have ht := squareScoreSum a E 1
  unfold repAction at ht
  simp only [modelOne,Matrix.mul_one] at ht
  exact ht.symm

theorem realSquare {z : ℂ} (hz : 0 ≤ z) : (z^2).re = z.re^2 := by
  rw [sq,Complex.mul_re,← (Complex.nonneg_iff.mp hz).2,zero_mul,sub_zero,sq]

theorem squareRealSum (he : E.PosSemidef) :
    ∑ s : SquareCopies a, (squareEffect a E s).trace.re = E.trace.re ^ 2 := by
  rw [← Complex.re_sum,squareWeightSum,realSquare he.trace_nonneg]

theorem squareRealScore (he : E.PosSemidef) {P : CMatrix (Fin d)} (hp : P.PosSemidef) :
    (planeScore a E P)^2 =
      ∑ s : SquareCopies a, planeScore s.1 (squareEffect a E s) P := by
  unfold planeScore
  rw [← Complex.re_sum,← squareScoreSum,realSquare (positivePair he (physicalPositive a hp))]

variable [NeZero d]

theorem squareAverage (he : E.PosSemidef) (h : b ≤ d) :
    (∫ U, (planeScore a E (randomProjector h U))^2 ∂rotations d) =
    ∑ s : SquareCopies a, ((sectorDim s.1 b : ℝ) / sectorDim s.1 d) *
      (squareEffect a E s).trace.re := by
  have hI (s : SquareCopies a) :
      Integrable (fun U => planeScore s.1 (squareEffect a E s) (randomProjector h U))
        (rotations d) :=
    ((scoreContinuous _ _).comp (outerContinuous h)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (U : Rotation d) := squareRealScore a E he
    (show (randomProjector h U).PosSemidef from posSemidef_self_mul_conjTranspose _)
  simp_rw [heq]
  rw [integral_finsetSum _ fun s _ => hI s]
  exact Finset.sum_congr rfl (fun s _ => outerScore _ _ h)

end
end TrimmedKeyl487
