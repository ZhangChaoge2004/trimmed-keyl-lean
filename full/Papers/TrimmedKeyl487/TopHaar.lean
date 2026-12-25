import Papers.TrimmedKeyl487.TopCovariance
import Papers.TrimmedKeyl487.ProjectedDensity

open QIT Matrix MeasureTheory MeasureTheory.Measure
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f : ℕ} [NeZero m] (h : f < m)

theorem rotateFixedLaw (X : CMatrix (Fin m)) :
    (rotations m).map (fun U => rotateBody U (topPlane h X)) = planeHaar h.le := by
  obtain ⟨V,hv⟩ := topRotation h X
  have he : (fun U => rotateBody U (topPlane h X)) = randomProjector h.le ∘ (· * V) := by
    funext U
    rw [hv,rotateProjector]
    rfl
  rw [he,← Measure.map_map (outerContinuous h.le).measurable (measurable_mul_const V),
    map_mul_right_eq_self]
  rfl

theorem measurableCProduct {A : Type} [MeasurableSpace A] {i j k : Type} [Fintype j]
    {F : A → Matrix i j ℂ} {G : A → Matrix j k ℂ} (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun x => F x * G x) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ (fun _ _ => hf.eval_matrix.mul hg.eval_matrix)

theorem measurableAdjoint {A : Type} [MeasurableSpace A] {i j : Type}
    {F : A → Matrix i j ℂ} (hf : Measurable F) : Measurable (fun x => (F x)ᴴ) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [Matrix.conjTranspose_apply]
  exact (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hf.eval_matrix

omit [NeZero m] in
theorem rotatedJoint (h : f < m) :
    Measurable (fun p : Rotation m × CMatrix (Fin m) => rotateBody p.1 (topPlane h p.2)) := by
  have hv : Measurable (fun U : Rotation m => U.val) := continuous_subtype_val.measurable
  exact measurableCProduct (measurableCProduct (hv.comp measurable_fst)
    ((topMeasurable h).comp measurable_snd)) (measurableAdjoint (hv.comp measurable_fst))

set_option maxHeartbeats 800000 in
theorem topHaar : (gueLaw m).map (topPlane h) = planeHaar h.le := by
  ext S hs
  let T := (fun p : Rotation m × CMatrix (Fin m) => rotateBody p.1 (topPlane h p.2)) ⁻¹' S
  have ht : MeasurableSet T := rotatedJoint h hs
  have h₁ (U : Rotation m) : gueLaw m (Prod.mk U ⁻¹' T) = (gueLaw m).map (topPlane h) S := by
    have hu : Measurable (fun X => rotateBody U (topPlane h X)) :=
      (rotateBodyContinuous U).measurable.comp (topMeasurable h)
    rw [← topInvariant U h,Measure.map_apply hu hs]
    rfl
  have h₂ (X : CMatrix (Fin m)) : rotations m ((fun U => (U,X)) ⁻¹' T) = planeHaar h.le S := by
    have hc : Measurable (fun U : Rotation m => rotateBody U (topPlane h X)) :=
      ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.matrix_conjTranspose).measurable
    exact (Measure.map_apply (μ := rotations m) hc hs).symm.trans
      (congrArg (fun ν : Measure (CMatrix (Fin m)) => ν S) (rotateFixedLaw h X))
  have hp := (Measure.prod_apply (μ := rotations m) (ν := gueLaw m) ht).symm.trans
    (Measure.prod_apply_symm ht)
  simpa only [h₁,h₂,lintegral_const,measure_univ,mul_one] using hp

end
end TrimmedKeyl487
