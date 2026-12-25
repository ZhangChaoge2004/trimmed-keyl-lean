import Papers.TrimmedKeyl487.OUFloorTime

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem floorFisherAntitone (hh : BoundedWeight h B) (hc : 0 < c) (hf : ∀ x, c ≤ h x) :
    AntitoneOn (fun s => fisher (timeOU s h)) (Ioi (0:ℝ)) := by
  intro s hs t _ hst
  have he := fisherShift hh (show 0 < s from hs) (sub_nonneg.mpr hst) hc hf
  rw [sub_add_cancel] at he
  exact he.trans (mul_le_of_le_one_left (fisherNonnegative (timeOUBounded hh s))
    (Real.exp_le_one_iff.mpr (by linarith)))

theorem floorFisherRate (hh : BoundedWeight h B) (hc : 0 < c) (hf : ∀ x, c ≤ h x)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) :
    t * fisher (timeOU t h) ≤ weightEntropy (stdGaussian E) h := by
  obtain ⟨hi,he⟩ := floorIntegral hh hc hf hm
  have h0 : Ioc 0 t ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hk := hi.mono_set h0
  have hl : (∫ _ in Ioc 0 t, fisher (timeOU t h)) ≤
      ∫ s in Ioc 0 t, fisher (timeOU s h) := by
    refine integral_mono_ae (integrable_const _) hk ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact floorFisherAntitone hh hc hf hs.1 ht hs.2
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul] at hl
  rw [← he]
  exact hl.trans (setIntegral_mono_set hi
    (Eventually.of_forall fun s => fisherNonnegative (timeOUBounded hh s))
    (Eventually.of_forall h0))

end
end TrimmedKeyl487
