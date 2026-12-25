import Papers.TrimmedKeyl487.Twirl

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n b r : ℕ}

theorem projectedSector (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) (r : ℕ) :
    sectorDim (projectedShape a hb) r = sectorDim a r := by
  unfold sectorDim shapeGrid
  rw [projectedHeight]

theorem planeIntegrable [NeZero d] (a : Diagram d n) (J : Matrix (Fin d) (Fin b) ℂ) :
    Integrable (fun U : Rotation d => repAction a ((U.val * J) * (U.val * J)ᴴ)) (rotations d) := by
  have h : Continuous (fun U : Rotation d => U.val * J) :=
    continuous_subtype_val.matrix_mul continuous_const
  exact ((repContinuous a).comp (h.matrix_mul h.matrix_conjTranspose)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem innerAverage [NeZero b] (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b)
    (J : Matrix (Fin d) (Fin b) ℂ) {K : Matrix (Fin b) (Fin r) ℂ} (hk : Kᴴ * K = 1) :
    (∫ W : Rotation b,
      repAction a (J * ((W.val * K) * (W.val * K)ᴴ) * Jᴴ) ∂rotations b) =
      ((sectorDim a r : ℂ) / (sectorDim a b : ℂ)) • repAction a (J * Jᴴ) := by
  have he := planeAverage (projectedShape a hb) hk
  have hi := planeIntegrable (projectedShape a hb) K
  rw [projectedSector,sectorDimFull,← projectedDim] at he
  unfold repAction at he hi
  unfold RepIndex at he
  rw [projectedHeight] at he hi
  change (∫ W : Rotation b, modelAction (fitHeight _ (gridFits a))
      (J * ((W.val * K) * (W.val * K)ᴴ) * Jᴴ) ∂rotations b) =
    _ • modelAction (fitHeight _ (gridFits a)) (J * Jᴴ)
  simp_rw [rectConjugate (gridFits a) hb]
  rw [passConjugate hi,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    rectProjector (gridFits a) hb]

theorem nestedAverage [NeZero b] (a : Diagram d n)
    (J : Matrix (Fin d) (Fin b) ℂ) {K : Matrix (Fin b) (Fin r) ℂ} (hk : Kᴴ * K = 1) :
    (∫ W : Rotation b,
      repAction a ((J * (W.val * K)) * (J * (W.val * K))ᴴ) ∂rotations b) =
      ((sectorDim a r : ℂ) / (sectorDim a b : ℂ)) • repAction a (J * Jᴴ) := by
  by_cases hb : ∀ p, shapeGrid a p ≤ b
  · rw [← innerAverage a hb J hk]
    apply integral_congr_ae
    filter_upwards with W
    rw [conjTranspose_mul J,← Matrix.mul_assoc,Matrix.mul_assoc J]
  · have he (X : Matrix (Fin b) (Fin r) ℂ) :
        repAction a ((J * X) * (J * X)ᴴ) = 0 :=
      sectorMissing a hb ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_le_width J)))
    simp_rw [he,sectorMissing a hb ((rank_mul_le_left _ _).trans (rank_le_width J))]
    simp

end
end TrimmedKeyl487
