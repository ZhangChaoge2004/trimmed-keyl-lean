import Papers.TrimmedKeyl487.PlaneExperiment

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {P : CMatrix (Fin d)} {J : Matrix (Fin d) (Fin b) ℂ}

theorem planeRecordProbability (hn : 0 < n) (hp : isPlane b P) :
    IsProbabilityMeasure (planeRecordLaw n b P) := by
  obtain ⟨J,hj,rfl⟩ := planeHasFrame hp
  have h (W : Rotation b) : recordLaw (planeKet hj W).state.pos n univ = 1 := by
    have := recordProbability (planeKet hj W).state.pos n (planeKet hj W).state.trace_eq_one
    exact measure_univ
  constructor
  rw [← planeAverageLaw hn hj MeasurableSet.univ]
  simp_rw [h]
  simp

theorem planeFlagProbability (hn : 0 < n) (hp : isPlane b P) :
    IsProbabilityMeasure (planeFlagLaw n b P) := by
  have h := (planeRecordProbability hn hp).measure_univ
  rw [planeRecordLaw,Measure.map_apply (measurableEmbedding_prodMk_left _).measurable
    MeasurableSet.univ,preimage_univ] at h
  exact ⟨h⟩

end
end TrimmedKeyl487
