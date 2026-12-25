import Papers.TrimmedKeyl487.Rotation

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {ι κ Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace Y] {μ : Measure Y}

theorem passConjugate {f : Y → CMatrix ι} (hf : Integrable f μ) (L : Matrix κ ι ℂ) :
    (∫ y, L * f y * Lᴴ ∂μ) = L * (∫ y, f y ∂μ) * Lᴴ := by
  let T : CMatrix ι →ₗ[ℂ] CMatrix κ :=
    { toFun := fun X => L * X * Lᴴ
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  exact T.toContinuousLinearMap.integral_comp_comm hf

theorem passTrace {f : Y → CMatrix ι} (hf : Integrable f μ) :
    (∫ y, (f y).trace ∂μ) = (∫ y, f y ∂μ).trace :=
  (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.integral_comp_comm hf

variable {d n b : ℕ} [NeZero d]
def orbitConjugate (a : Diagram d n) (X : CMatrix (RepIndex a)) (U : Rotation d) :=
  repAction a U.val * X * (repAction a U.val)ᴴ

theorem orbitIntegrable (a : Diagram d n) (X : CMatrix (RepIndex a)) :
    Integrable (orbitConjugate a X) (rotations d) := by
  have h := (repContinuous a).comp (continuous_subtype_val (p := fun x => x ∈ unitary _))
  exact ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem orbitCommute (a : Diagram d n) (X : CMatrix (RepIndex a)) (V : Rotation d) :
    (∫ U, orbitConjugate a X U ∂rotations d) * repAction a V.val =
      repAction a V.val * (∫ U, orbitConjugate a X U ∂rotations d) := by
  have he := integral_mul_left_eq_self (μ := rotations d) (orbitConjugate a X) V
  have hf : (fun U : Rotation d => orbitConjugate a X (V * U)) =
      fun U => repAction a V.val * orbitConjugate a X U * (repAction a V.val)ᴴ := by
    funext U
    change repAction a (V.val * U.val) * X * (repAction a (V.val * U.val))ᴴ = _
    unfold orbitConjugate repAction
    rw [modelMul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hf,passConjugate (orbitIntegrable a X)] at he
  have hu : (repAction a V.val)ᴴ * repAction a V.val = 1 := (Unitary.mem_iff.mp (repUnitary a V.val V.property)).1
  conv_lhs => rw [← he,Matrix.mul_assoc _ _ (repAction a V.val),hu,Matrix.mul_one]

theorem orbitTrace (a : Diagram d n) (X : CMatrix (RepIndex a)) :
    (∫ U, orbitConjugate a X U ∂rotations d).trace = X.trace := by
  rw [← passTrace (orbitIntegrable a X)]
  have he : ∀ U, (orbitConjugate a X U).trace = X.trace := by
    intro U
    have hu : (repAction a U.val)ᴴ * repAction a U.val = 1 := (Unitary.mem_iff.mp (repUnitary a U.val U.property)).1
    rw [orbitConjugate,trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  simp_rw [he]
  simp

theorem orbitAverage (a : Diagram d n) (X : CMatrix (RepIndex a)) :
    (∫ U, orbitConjugate a X U ∂rotations d) =
      (X.trace / (Fintype.card (RepIndex a) : ℂ)) • (1 : CMatrix (RepIndex a)) := by
  obtain ⟨c,hc⟩ := commutingScalar a _ (orbitCommute a X)
  have ht := orbitTrace a X
  have hp : 0 < Fintype.card (RepIndex a) := Fintype.card_pos_iff.mpr ⟨⟨0,modelDimPos _⟩⟩
  rw [hc,trace_smul,trace_one,smul_eq_mul] at ht
  rw [hc,← ht,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

theorem planeAverage (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (∫ U : Rotation d, repAction a ((U.val * J) * (U.val * J)ᴴ) ∂rotations d) =
      ((sectorDim a b : ℂ) / (sectorDim a d : ℂ)) • (1 : CMatrix (RepIndex a)) := by
  have h := orbitAverage a (repAction a (J * Jᴴ))
  rw [sectorTrace a hj] at h
  rw [sectorDimFull,← h]
  apply integral_congr_ae
  filter_upwards with U
  unfold orbitConjugate repAction
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ J Jᴴ,modelMul,
    modelMul,modelStar]

end
end TrimmedKeyl487
