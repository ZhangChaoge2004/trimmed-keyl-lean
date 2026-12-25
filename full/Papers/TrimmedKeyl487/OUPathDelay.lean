import Papers.TrimmedKeyl487.OUFisherChain
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem floorEvolved (hh : BoundedWeight h B) (hc : 0 < c) (hf : ∀ x, c ≤ h x)
    (hs : 0 < s) : PositiveC1 (timeOU s h) B c (ouGradBound E s B) :=
  ⟨timeOUBounded hh s,hc,timeOUFloor hh hf s,(timeOUSmooth hh hs).of_le (by simp),
    timeOUDiffBound hh hs⟩

theorem delayedPath (hh : BoundedWeight h B) (hs : 0 ≤ s) (hst : s ≤ t) :
    negativeEntropyPath (timeOU s h) (t-s) = negativeEntropyPath h t := by
  rw [negativeEntropyPath,timeOUAdd hh (sub_nonneg.mpr hst) hs,sub_add_cancel]
  rfl

theorem delayedFar (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    Tendsto (negativeEntropyPath h) atTop (𝓝 0) := by
  have he := ouFarEntropy (timeOUBounded hh 1) (timeOUSmooth hh zero_lt_one).continuous
    ((timeOUMass hh zero_le_one).trans hm)
  have hn : Tendsto (negativeEntropyPath (timeOU 1 h)) atTop (𝓝 0) := by
    simpa only [neg_zero] using! he.neg
  have hd : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id
  refine (hn.comp hd).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact delayedPath hh zero_le_one ht

theorem delayedDiff (hh : BoundedWeight h B) (hc : 0 < c) (hf : ∀ x, c ≤ h x)
    (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    HasDerivAt (negativeEntropyPath h) (fisher (timeOU t h)) t := by
  have h0 : 0 < t := ht
  have hs := half_pos h0
  have hst := half_lt_self h0
  have hd := pathDiff (floorEvolved hh hc hf hs) (t-t/2) (sub_pos.mpr hst)
  rw [timeOUAdd hh (sub_nonneg.mpr hst.le) hs.le,sub_add_cancel] at hd
  refine (hd.comp_sub_const t (t/2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hst] with r hr
  exact (delayedPath hh hs.le (le_of_lt hr)).symm

end
end TrimmedKeyl487
