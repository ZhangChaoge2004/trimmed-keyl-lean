import Papers.TrimmedKeyl487.SampleFrames

open QIT Matrix MeasureTheory MeasureTheory.Measure
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f r : ℕ} (h : f ≤ m) (k : r ≤ f)

theorem nestedJointMeasurable :
    Measurable (fun p : Rotation m × Rotation f => nestedProjector h k p.1 p.2) := by
  have hu := (randomFrameContinuous h).measurable
  have hw := (randomFrameContinuous k).measurable
  have hj := measurableCProduct (hu.comp (measurable_fst (β := Rotation f)))
    (hw.comp measurable_snd)
  exact measurableCProduct hj (measurableAdjoint hj)

variable [NeZero m]

theorem drawnPlaneMeasurable :
    Measurable (fun p : CMatrix (Fin m) × Rotation f => drawnPlane h k p.1 p.2) :=
  by
    simpa only [Function.comp_def,drawnPlane] using
      (nestedJointMeasurable h k).comp (((planeLiftMeasurable h).comp measurable_fst).prodMk measurable_snd)

theorem plantedPlaneMeasurable (t : f < m) :
    Measurable (fun p : CMatrix (Fin m) × Rotation f => plantedPlane t k p.1 p.2) :=
  by
    simpa only [Function.comp_def,plantedPlane] using
      (drawnPlaneMeasurable t.le k).comp (((topMeasurable t).comp measurable_fst).prodMk measurable_snd)

omit [NeZero m] in
theorem nestedFixedMeasurable (U : Rotation m) : Measurable (nestedProjector h k U) := by
  have hw : Continuous (fun W => randomFrame h U * randomFrame k W) :=
    continuous_const.matrix_mul (randomFrameContinuous k)
  exact (hw.matrix_mul hw.matrix_conjTranspose).measurable

omit [NeZero m] in
theorem nestedFixedLaw [NeZero f] {U V : Rotation m}
    (he : randomProjector h U = randomProjector h V) :
    (rotations f).map (nestedProjector h k V) = (rotations f).map (nestedProjector h k U) := by
  obtain ⟨Q,hq⟩ := changeFrame (randomFrameIso h U) (randomFrameIso h V) he
  have hh : nestedProjector h k V = nestedProjector h k U ∘ (Q * ·) := by
    funext W
    have ha : randomFrame h V * randomFrame k W = randomFrame h U * randomFrame k (Q * W) := by
      rw [hq]
      change randomFrame h U * Q.val * (W.val * frame k) = randomFrame h U * (Q.val * W.val * frame k)
      rw [Matrix.mul_assoc,Matrix.mul_assoc Q.val]
    unfold nestedProjector
    simp only [Function.comp_apply,ha]
  rw [hh,← Measure.map_map (nestedFixedMeasurable h k U) (measurable_const_mul Q),
    map_mul_left_eq_self]

end
end TrimmedKeyl487
