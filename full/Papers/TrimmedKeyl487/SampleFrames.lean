import Papers.TrimmedKeyl487.TopHaar
import Papers.TrimmedKeyl487.CompactLift

open QIT Matrix MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f r : ℕ} (h : f ≤ m)

open Classical in
def asPlane (P : CMatrix (Fin m)) :=
  if P ∈ range (randomProjector h) then P else randomProjector h 1

theorem asPlaneMeasurable [NeZero m] : Measurable (asPlane h) := by
  have hc := (isCompact_range (outerContinuous h)).isClosed
  exact Measurable.ite hc.measurableSet measurable_id measurable_const

theorem asPlaneRange (P : CMatrix (Fin m)) : ∃ U, randomProjector h U = asPlane h P := by
  unfold asPlane
  split
  · assumption
  · exact ⟨1,rfl⟩

theorem planeLiftExists [NeZero m] :
    ∃ u : CMatrix (Fin m) → Rotation m, Measurable u ∧
      ∀ P, randomProjector h (u P) = asPlane h P := by
  let : TopologicalSpace.MetrizableSpace (CMatrix (Fin m)) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin m → Fin m → ℂ))
  let : TopologicalSpace.MetrizableSpace (Rotation m) :=
    TopologicalSpace.MetrizableSpace.subtype {U : CMatrix (Fin m) | U ∈ Rotation m}
  let : MetricSpace (Rotation m) := TopologicalSpace.metrizableSpaceMetric _
  exact measurableCompactLift (outerContinuous h) (asPlaneMeasurable h) (asPlaneRange h)

variable [NeZero m]

def planeLift := (planeLiftExists h).choose

theorem planeLiftMeasurable : Measurable (planeLift h) := (planeLiftExists h).choose_spec.1

theorem planeLiftProjector (U : Rotation m) :
    randomProjector h (planeLift h (randomProjector h U)) = randomProjector h U := by
  rw [planeLift,(planeLiftExists h).choose_spec.2,asPlane,ite_eq_left (mem_range_self _)]

theorem planeLiftTop (t : f < m) (X : CMatrix (Fin m)) :
    randomProjector t.le (planeLift t.le (topPlane t X)) = topPlane t X := by
  obtain ⟨V,he⟩ := topRotation t X
  rw [he,planeLiftProjector]

def drawnPlane (k : r ≤ f) (P : CMatrix (Fin m)) (W : Rotation f) :=
  nestedProjector h k (planeLift h P) W

def plantedPlane (t : f < m) (k : r ≤ f) (X : CMatrix (Fin m)) (W : Rotation f) :=
  drawnPlane t.le k (topPlane t X) W

theorem plantedIsPlane (t : f < m) (k : r ≤ f) (X : CMatrix (Fin m)) (W : Rotation f) :
    isPlane r (plantedPlane t k X W) :=
  isoPlane (nestedIso (randomFrameIso t.le _) (randomFrameIso k _))

theorem plantedInside (t : f < m) (k : r ≤ f) (X : CMatrix (Fin m)) (W : Rotation f) :
    topPlane t X * plantedPlane t k X W = plantedPlane t k X W := by
  have eq := nestedInside t.le k (planeLift t.le (topPlane t X)) W
  rw [planeLiftTop] at eq
  exact eq

end
end TrimmedKeyl487
