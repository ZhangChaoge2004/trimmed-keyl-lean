import Papers.TrimmedKeyl487.PaddedList

open Set MeasureTheory Classical
namespace TrimmedKeyl487
noncomputable section

variable {H : ℕ} [NeZero H]

def maxIndices (z : Fin H → ℝ) : Finset (Fin H) :=
  Finset.univ.filter fun i => ∀ j, z j ≤ z i

omit [NeZero H] in
theorem maxIndicesMem (z : Fin H → ℝ) (i : Fin H) :
    i ∈ maxIndices z ↔ ∀ j, z j ≤ z i := by simp [maxIndices]

theorem maxIndicesNonempty (z : Fin H → ℝ) : (maxIndices z).Nonempty := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  exact ⟨i,(maxIndicesMem z i).mpr fun j => hi j (Finset.mem_univ j)⟩

def firstMax (z : Fin H → ℝ) : Fin H := (maxIndices z).min' (maxIndicesNonempty z)

theorem firstMaxSpec (z : Fin H → ℝ) (j : Fin H) : z j ≤ z (firstMax z) :=
  (maxIndicesMem z _).mp (Finset.min'_mem _ _) j

theorem firstMaxEq (z : Fin H → ℝ) (i : Fin H) :
    firstMax z = i ↔ (∀ j, z j ≤ z i) ∧ ∀ j, j < i → z j < z i := by
  constructor
  · rintro rfl
    refine ⟨firstMaxSpec z,fun j hj => lt_of_not_ge fun h => ?_⟩
    have hm : j ∈ maxIndices z :=
      (maxIndicesMem z j).mpr fun l => (firstMaxSpec z l).trans h
    exact (not_le.mpr hj) (Finset.min'_le _ _ hm)
  · rintro ⟨h,h'⟩
    refine le_antisymm (Finset.min'_le _ _ ((maxIndicesMem z i).mpr h)) ?_
    exact le_of_not_gt fun hb => (not_lt_of_ge (firstMaxSpec z i)) (h' _ hb)

theorem firstMaxMeas : Measurable (firstMax (H := H)) := by
  apply measurable_to_countable'
  intro i
  have h : firstMax ⁻¹' {i} = (⋂ j, {z : Fin H → ℝ | z j ≤ z i}) ∩
      (⋂ j, ⋂ (_ : j < i), {z : Fin H → ℝ | z j < z i}) := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,firstMaxEq,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [h]
  exact (MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))

end
end TrimmedKeyl487
