import Papers.TrimmedKeyl487.SquareEffects
import Papers.TrimmedKeyl487.SquareLimit

open QIT Matrix MeasureTheory
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n b r : ℕ} (a : Diagram d n)

theorem squareNonempty : Nonempty (SquareCopies a) := by
  by_contra hn
  let : IsEmpty (SquareCopies a) := not_nonempty_iff.mp hn
  have h := squareComplete a
  rw [Fintype.sum_empty] at h
  let j : RepIndex a := ⟨0,modelDimPos (heights a)⟩
  have he := congrArg (fun X : CMatrix (SquareIndex a) => X (j,j) (j,j)) h
  simp at he

def dimFraction (b : ℕ) (t : Diagram d n) :=
  (sectorDim t b : ℝ) / sectorDim t d

theorem squareMaxExists (b : ℕ) :
    ∃ t : Diagram d (n+n), 0 < subMultiplicity (squareSpace a) t ∧
      ∀ u : Diagram d (n+n), 0 < subMultiplicity (squareSpace a) u →
        dimFraction b u ≤ dimFraction b t := by
  let := squareNonempty a
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset (SquareCopies a))
    (fun s => dimFraction b s.1) Finset.univ_nonempty
  refine ⟨s.1,Nat.zero_lt_of_lt s.2.isLt,fun u hu => ?_⟩
  exact hs ⟨u,⟨0,hu⟩⟩ (Finset.mem_univ _)

def squareMax (b : ℕ) := dimFraction b (squareMaxExists a b).choose

theorem squareMaxAttained (b : ℕ) :
    ∃ t : Diagram d (n+n), 0 < subMultiplicity (squareSpace a) t ∧
      dimFraction b t = squareMax a b :=
  ⟨_,(squareMaxExists a b).choose_spec.1,rfl⟩

theorem squareMaxBound (b : ℕ) (t : Diagram d (n+n))
    (hp : 0 < subMultiplicity (squareSpace a) t) : dimFraction b t ≤ squareMax a b :=
  (squareMaxExists a b).choose_spec.2 t hp

variable (E : CMatrix (RepIndex a))

def squareMix (s : SquareCopies a) := (squareEffect a E s).trace.re / E.trace.re ^ 2

theorem squareMixNonneg (he : E.PosSemidef) (s : SquareCopies a) : 0 ≤ squareMix a E s :=
  div_nonneg (Complex.nonneg_iff.mp (squareEffectPositive a E he s).trace_nonneg).1 (sq_nonneg _)

theorem squareMixSum (he : E.PosSemidef) (ht : 0 < E.trace.re) :
    ∑ s : SquareCopies a, squareMix a E s = 1 := by
  unfold squareMix
  rw [← Finset.sum_div,squareRealSum a E he,div_self (pow_ne_zero _ ht.ne')]

theorem squareMixBound (he : E.PosSemidef) (ht : 0 < E.trace.re) (b : ℕ) :
    ∑ s : SquareCopies a, squareMix a E s * dimFraction b s.1 ≤ squareMax a b := by
  calc
    _ ≤ ∑ s : SquareCopies a, squareMix a E s * squareMax a b := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (squareMaxBound a b s.1 (Nat.zero_lt_of_lt s.2.isLt)) (squareMixNonneg a E he s)
    _ = _ := by rw [← Finset.sum_mul,squareMixSum a E he ht,one_mul]

variable [NeZero d] (h : b ≤ d) (k : r ≤ b)

theorem frameSecondExact (he : E.PosSemidef) (hr : 0 < r) (hp : 0 < marginalDensity a E r) :
    (∫ U, framePosterior a E h r U ^ 2 ∂rotations d) =
      ((sectorDim a d : ℝ) / sectorDim a b)^2 *
        ∑ s : SquareCopies a, squareMix a E s * dimFraction b s.1 := by
  have hf (U : Rotation d) : framePosterior a E h r U =
      ((sectorDim a d : ℝ) / sectorDim a b) * (planeScore a E (randomProjector h U) / E.trace.re) :=
    ite_eq_left ((marginalPositive a E hr).mp hp)
  simp_rw [hf,mul_pow,div_pow]
  rw [integral_const_mul,integral_div,squareAverage a E he h,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold squareMix dimFraction
  ring

theorem frameSecondBound (he : E.PosSemidef) (hr : 0 < r) (hp : 0 < marginalDensity a E r) :
    (∫ U, framePosterior a E h r U ^ 2 ∂rotations d) ≤
      ((sectorDim a d : ℝ) / sectorDim a b)^2 * squareMax a b := by
  rw [frameSecondExact a E h he hr hp]
  exact mul_le_mul_of_nonneg_left (squareMixBound a E he ((marginalPositive a E hr).mp hp).2 b)
    (sq_nonneg _)

variable {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word d n))

include k in
theorem posteriorSecondBound (hr : 0 < r) :
    ∀ᵐ z ∂recordPrior M r, 0 < sectorDim z.1 b ∧
      1 ≤ (∫ P, projectedDensity M b r z P ^ 2 ∂planeHaar h) ∧
      (∫ P, projectedDensity M b r z P ^ 2 ∂planeHaar h) ≤
        ((sectorDim z.1 d : ℝ) / sectorDim z.1 b)^2 * squareMax z.1 b := by
  filter_upwards [priorSupport M r] with z hz
  refine ⟨(posteriorPositiveFormula z.1 _ h k hr hz).1,projectedSecondGeOne M h k z,?_⟩
  rw [projectedSecond M h r z]
  exact frameSecondBound z.1 _ h (densityPositive M z.1 z.2) hr hz

end
end TrimmedKeyl487
