import Papers.TrimmedKeyl487.NestedLaw

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section

theorem mapPairFirst {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : A → C} {H : C × B → D}
    (hf : Measurable F) (hh : Measurable H) :
    (μ.prod ν).map (fun p => H (F p.1,p.2)) = ((μ.map F).prod ν).map H := by
  have he := Measure.map_prod_map μ ν hf (measurable_id (α := B))
  rw [Measure.map_id] at he
  rw [he,Measure.map_map hh (hf.prodMap measurable_id)]
  rfl

theorem sameSliceLaw {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν]
    {F G : A × B → C} (hf : Measurable F) (hg : Measurable G)
    (he : ∀ a, ν.map (fun b => F (a,b)) = ν.map (fun b => G (a,b))) :
    (μ.prod ν).map F = (μ.prod ν).map G := by
  ext S hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,Measure.prod_apply (hf hs),
    Measure.prod_apply (hg hs)]
  apply lintegral_congr
  intro a
  have hu : Measurable (fun b => F (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun b => G (a,b)) := hg.comp (measurable_const.prodMk measurable_id)
  exact (Measure.map_apply (μ := ν) hu hs).symm.trans
    ((congrArg (fun ν' : Measure C => ν' S) (he a)).trans (Measure.map_apply hv hs))

variable {m f r : ℕ} [NeZero m] [NeZero f] (t : f < m) (k : r ≤ f)

def plantedPair (p : CMatrix (Fin m) × Rotation f) :=
  (topPlane t p.1, plantedPlane t k p.1 p.2)

def haarPair (p : Rotation m × Rotation f) :=
  (randomProjector t.le p.1, nestedProjector t.le k p.1 p.2)

def drawnPair (p : CMatrix (Fin m) × Rotation f) :=
  (p.1, drawnPlane t.le k p.1 p.2)

omit [NeZero f] in
theorem drawnPairMeasurable : Measurable (drawnPair t k) :=
  measurable_fst.prodMk (drawnPlaneMeasurable t.le k)

omit [NeZero f] in
theorem plantedPairMeasurable : Measurable (plantedPair t k) :=
  ((topMeasurable t).comp measurable_fst).prodMk (plantedPlaneMeasurable k t)

omit [NeZero m] [NeZero f] in
theorem haarPairMeasurable : Measurable (haarPair t k) :=
  ((outerContinuous t.le).measurable.comp measurable_fst).prodMk (nestedJointMeasurable t.le k)

theorem plantedPairLaw :
    ((gueLaw m).prod (rotations f)).map (plantedPair t k) =
      ((rotations m).prod (rotations f)).map (haarPair t k) := by
  have hd := drawnPairMeasurable t k
  have h₁ := mapPairFirst (gueLaw m) (rotations f) (topMeasurable t) hd
  rw [topHaar] at h₁
  have h₂ := mapPairFirst (rotations m) (rotations f) (outerContinuous t.le).measurable hd
  refine h₁.trans (h₂.symm.trans ?_)
  apply sameSliceLaw _ _ (hd.comp ((outerContinuous t.le).measurable.prodMap measurable_id))
    (haarPairMeasurable t k)
  intro U
  have hl := nestedFixedLaw t.le k (planeLiftProjector t.le U).symm
  have hh := congrArg (fun μ : Measure (CMatrix (Fin m)) => μ.map (Prod.mk (randomProjector t.le U))) hl
  have hp : Measurable (Prod.mk (randomProjector t.le U) :
      CMatrix (Fin m) → CMatrix (Fin m) × CMatrix (Fin m)) :=
    measurable_const.prodMk measurable_id
  simp only [Measure.map_map hp (nestedFixedMeasurable t.le k _)] at hh
  exact hh

end
end TrimmedKeyl487
