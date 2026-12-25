import Papers.TrimmedKeyl487.Nested

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d n b r : ℕ}

def frame (h : b ≤ d) : Matrix (Fin d) (Fin b) ℂ :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

theorem frameIso (h : b ≤ d) : (frame h)ᴴ * frame h = 1 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.one_apply,frame,eq_comm]

theorem rotationIso (U : Rotation d) : U.valᴴ * U.val = 1 := U.property.1

def randomFrame (h : b ≤ d) (U : Rotation d) := U.val * frame h

theorem randomFrameIso (h : b ≤ d) (U : Rotation d) :
    (randomFrame h U)ᴴ * randomFrame h U = 1 :=
  nestedIso (rotationIso U) (frameIso h)

theorem randomFrameContinuous (h : b ≤ d) : Continuous (randomFrame h) :=
  continuous_subtype_val.matrix_mul continuous_const

theorem changeFrame {J L : Matrix (Fin d) (Fin b) ℂ}
    (_hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (he : J * Jᴴ = L * Lᴴ) :
    ∃ Q : Rotation b, L = J * Q.val := by
  have h : J * (Jᴴ * L) = L := by rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,hl,Matrix.mul_one]
  have hi : (Jᴴ * L)ᴴ * (Jᴴ * L) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,h,hl]
  exact ⟨⟨Jᴴ * L,hi,_root_.mul_eq_one_comm.mp hi⟩,h.symm⟩

theorem innerIndependent [NeZero b] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J L : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (he : J * Jᴴ = L * Lᴴ) (K : Matrix (Fin b) (Fin r) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ → E) :
    (∫ W : Rotation b, F (L * (W.val * K)) ∂rotations b) =
      ∫ W : Rotation b, F (J * (W.val * K)) ∂rotations b := by
  obtain ⟨Q,rfl⟩ := changeFrame hj hl he
  rw [← integral_mul_left_eq_self (μ := rotations b) (fun W : Rotation b => F (J * (W.val * K))) Q]
  apply integral_congr_ae
  filter_upwards with W
  change F (J * Q.val * (W.val * K)) = F (J * (Q.val * W.val * K))
  rw [Matrix.mul_assoc,Matrix.mul_assoc]

theorem outerInvariant [NeZero d] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : b ≤ d) (V : Rotation d) (F : Matrix (Fin d) (Fin b) ℂ → E) :
    (∫ U : Rotation d, F (V.val * randomFrame h U) ∂rotations d) =
      ∫ U : Rotation d, F (randomFrame h U) ∂rotations d := by
  rw [← integral_mul_left_eq_self (μ := rotations d) (fun U => F (randomFrame h U)) V]
  apply integral_congr_ae
  filter_upwards with U
  change F (V.val * (U.val * frame h)) = F (V.val * U.val * frame h)
  rw [Matrix.mul_assoc]

def randomProjector (h : b ≤ d) (U : Rotation d) :=
  randomFrame h U * (randomFrame h U)ᴴ

def nestedProjector (h : b ≤ d) (k : r ≤ b) (U : Rotation d) (W : Rotation b) :=
  (randomFrame h U * randomFrame k W) * (randomFrame h U * randomFrame k W)ᴴ

theorem innerPlane [NeZero b] (a : Diagram d n) (h : b ≤ d) (k : r ≤ b) (U : Rotation d) :
    (∫ W, repAction a (nestedProjector h k U W) ∂rotations b) =
      ((sectorDim a r : ℂ) / (sectorDim a b : ℂ)) • repAction a (randomProjector h U) :=
  nestedAverage a _ (frameIso k)

theorem outerPlane [NeZero d] (a : Diagram d n) (h : b ≤ d) :
    (∫ U, repAction a (randomProjector h U) ∂rotations d) =
      ((sectorDim a b : ℂ) / (sectorDim a d : ℂ)) • (1 : CMatrix (RepIndex a)) :=
  planeAverage a (frameIso h)

theorem bothPlanes [NeZero d] [NeZero b] (a : Diagram d n) (h : b ≤ d) (k : r ≤ b) :
    (∫ U, ∫ W, repAction a (nestedProjector h k U W) ∂rotations b ∂rotations d) =
      ((sectorDim a r : ℂ) / (sectorDim a d : ℂ)) • (1 : CMatrix (RepIndex a)) := by
  simp_rw [innerPlane a h k]
  rw [integral_smul,outerPlane,smul_smul]
  by_cases hp : 0 < sectorDim a b
  · rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hp.ne')]
  · have hz : sectorDim a r = 0 := Nat.eq_zero_of_not_pos fun hr =>
      hp ((sectorDimPositive a b).mpr (((sectorDimPositive a r).mp hr).trans k))
    simp [hz]

theorem rotationsLaws (m : ℕ) [NeZero m] : IsProbabilityMeasure (rotations m) ∧
    (rotations m).IsMulLeftInvariant ∧ (rotations m).IsMulRightInvariant :=
  ⟨inferInstance,inferInstance,inferInstance⟩

theorem outerContinuous (h : b ≤ d) : Continuous (randomProjector h) :=
  (randomFrameContinuous h).matrix_mul (randomFrameContinuous h).matrix_conjTranspose

theorem nestedContinuous (h : b ≤ d) (k : r ≤ b) :
    Continuous (fun x : Rotation d × Rotation b => nestedProjector h k x.1 x.2) := by
  have hi := ((randomFrameContinuous h).comp (continuous_fst (Y := Rotation b))).matrix_mul
    ((randomFrameContinuous k).comp continuous_snd)
  exact hi.matrix_mul hi.matrix_conjTranspose

theorem nestedInside (h : b ≤ d) (k : r ≤ b) (U : Rotation d) (W : Rotation b) :
    randomProjector h U * nestedProjector h k U W = nestedProjector h k U W := by
  unfold randomProjector nestedProjector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (randomFrame h U),
    randomFrameIso,Matrix.mul_one]

end
end TrimmedKeyl487
