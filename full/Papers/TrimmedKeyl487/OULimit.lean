import Papers.TrimmedKeyl487.OUApprox

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B : ℝ}

theorem regularGapLimit (hh : BoundedWeight h B) {ι : Type*} {l : Filter ι}
    {s κ : ι → ℝ} (hs : Tendsto s l (𝓝[≥] 0)) (hk : Tendsto κ l (𝓝[≥] 0)) :
    Tendsto (fun i => meanGap (stdGaussian E) (timeOU (s i) (shiftDensity (κ i) h)) h)
      l (𝓝 0) := by
  have ht := ((hk.mono_right nhdsWithin_le_nhds).mul_const (1+B)).add ((timeOUApprox hh).comp hs)
  rw [zero_mul,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i => integral_nonneg (fun _ => norm_nonneg _)) ?_
  filter_upwards [hs.eventually self_mem_nhdsWithin,hk.eventually self_mem_nhdsWithin]
    with i hi hj
  exact regularGapBound hh hi hj

def ouRightPair : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))

theorem ouRightPairNonempty : ouRightPair.NeBot := by
  unfold ouRightPair
  infer_instance

theorem ouRightPairFirst : Tendsto Prod.fst ouRightPair (𝓝[≥] (0:ℝ)) :=
  tendsto_fst.mono_right (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

theorem ouRightPairSecond : Tendsto Prod.snd ouRightPair (𝓝[≥] (0:ℝ)) :=
  tendsto_snd.mono_right (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

def ouRegular (h : E → ℝ) (p : ℝ × ℝ) := timeOU p.1 (shiftDensity p.2 h)

theorem regularL1 (hh : BoundedWeight h B) :
    Tendsto (fun p => meanGap (stdGaussian E) (ouRegular h p) h) ouRightPair (𝓝 0) :=
  regularGapLimit hh ouRightPairFirst ouRightPairSecond

theorem regularAfterL1 (hh : BoundedWeight h B) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun p => meanGap (stdGaussian E) (timeOU t (ouRegular h p)) (timeOU t h))
      ouRightPair (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (regularL1 hh)
    (Eventually.of_forall fun p => integral_nonneg (fun _ => norm_nonneg _)) ?_
  filter_upwards [ouRightPairSecond.eventually self_mem_nhdsWithin] with p hp
  exact timeOUGap (timeOUBounded (shiftDensityBounds hh hp).1 p.1) hh ht

end
end TrimmedKeyl487
