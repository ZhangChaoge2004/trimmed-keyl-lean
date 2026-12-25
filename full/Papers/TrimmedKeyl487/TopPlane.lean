import Papers.TrimmedKeyl487.KyFan

open QIT Matrix MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f : ℕ}

def simpleHerm (m : ℕ) := {X : CMatrix (Fin m) | X.IsHermitian ∧ powerDet X ≠ 0}

theorem simpleMeasurable (m : ℕ) : MeasurableSet (simpleHerm m) := by
  have hc : IsClosed {X : CMatrix (Fin m) | X.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  exact hc.measurableSet.inter (powerDetContinuous.measurable (measurableSet_singleton (0 : ℂ)).compl)

theorem simpleFull (hm : 0 < m) : ∀ᵐ X ∂gueLaw m, X ∈ simpleHerm m :=
  (gueHermitianAE m).and (guePowerDet hm)

variable (h : f < m)

theorem topRotationExists {X : CMatrix (Fin m)} (hx : X.IsHermitian) :
    ∃ U : Rotation m, maximizesPlane f X (randomProjector h.le U) := by
  obtain ⟨U,v,e,hv,_⟩ := orderedSpectrum hx
  rw [e]
  exact ⟨U,planeMaximum h hv U⟩

open Classical in
def topPlane (X : CMatrix (Fin m)) :=
  if hx : X ∈ simpleHerm m then randomProjector h.le (topRotationExists h hx.1).choose
  else randomProjector h.le 1

theorem topRotation (X : CMatrix (Fin m)) :
    ∃ U : Rotation m, topPlane h X = randomProjector h.le U := by
  unfold topPlane
  split <;> exact ⟨_,rfl⟩

theorem topIsPlane (X : CMatrix (Fin m)) : isPlane f (topPlane h X) := by
  obtain ⟨U,he⟩ := topRotation h X
  rw [he]
  exact randomPlane _ _

theorem topMax {X : CMatrix (Fin m)} (hx : X ∈ simpleHerm m) :
    maximizesPlane f X (topPlane h X) := by
  rw [topPlane,dite_eq_left hx]
  exact (topRotationExists h hx.1).choose_spec

theorem topSpectrum {X : CMatrix (Fin m)} (hx : X ∈ simpleHerm m) :
    ∃ (U : Rotation m) (v : Fin m → ℝ), X = unitaryDiag U v ∧ StrictAnti v ∧
      topPlane h X = randomProjector h.le U ∧
      (topPlane h X * X).trace.re = ∑ i : Fin f, v (Fin.castLE h.le i) := by
  obtain ⟨U,v,e,hv,hs⟩ := orderedSpectrum hx.1
  have ht : topPlane h X = randomProjector h.le U :=
    maximizerUnique h hx.1 hx.2 (topMax h hx)
      (show maximizesPlane f X (randomProjector h.le U) by rw [e]; exact planeMaximum h hv U)
  refine ⟨U,v,e,hs hx.2,ht,?_⟩
  rw [ht,e,ownRead,← headScoreSum h.le]
  rfl

theorem topComparison {X : CMatrix (Fin m)} (hx : X ∈ simpleHerm m)
    {K : Matrix (Fin m) (Fin f) ℂ} (hk : Kᴴ * K = 1) :
    (K*Kᴴ*X).trace.re ≤ (topPlane h X * X).trace.re :=
  (topMax h hx).2 _ (isoPlane hk)

end
end TrimmedKeyl487
