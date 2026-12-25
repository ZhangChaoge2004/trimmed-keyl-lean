import Papers.TrimmedKeyl487.OUIntegralLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B t : ℝ}

def ouEntropyBound (t : ℝ) (h : E → ℝ) : Prop :=
  weightEntropy (stdGaussian E) (timeOU t h) ≤ Real.exp (-2*t)*weightEntropy (stdGaussian E) h ∧
  Real.exp (-2*t)*weightEntropy (stdGaussian E) h ≤
    Real.exp (-2*t)*Real.log (∫ x, h x^2 ∂stdGaussian E)

theorem ouPassLimit (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    (ht : 0 ≤ t) (hp : ∀ᶠ p in ouRightPair, ouEntropyBound t (ouRegular h p)) :
    ouEntropyBound t h := by
  have : ouRightPair.NeBot := ouRightPairNonempty
  have h1 := regularAfterEntropyLimit hh ht
  have h2 := (regularEntropyLimit hh).const_mul (Real.exp (-2*t))
  have h3 := (regularLogLimit hh hm).const_mul (Real.exp (-2*t))
  exact ⟨le_of_tendsto_of_tendsto h1 h2 (hp.mono fun _ hu => hu.1),
    le_of_tendsto_of_tendsto h2 h3 (hp.mono fun _ hu => hu.2)⟩

theorem regularPositiveParams :
    ∀ᶠ p in ouRightPair, 0 < p.1 ∧ 0 < p.2 := by
  have h1 : Tendsto Prod.fst ouRightPair (𝓝[>] (0:ℝ)) := tendsto_fst
  have h2 : Tendsto Prod.snd ouRightPair (𝓝[>] (0:ℝ)) := tendsto_snd
  exact (h1.eventually self_mem_nhdsWithin).and (h2.eventually self_mem_nhdsWithin)

theorem boundedViaRegular (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    (ht : 0 ≤ t) : ouEntropyBound t h := by
  refine ouPassLimit hh hm ht ?_
  filter_upwards [regularPositiveParams] with p hp
  obtain ⟨hb,h1,_⟩ := regularDensity hh hm hp.1.le hp.2
  exact standardOU hb h1 ht

end
end TrimmedKeyl487
