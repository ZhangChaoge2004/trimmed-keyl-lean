import Papers.TrimmedKeyl487.OUDistance
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B : ℝ}

theorem timeOUContinuous (hh : BoundedWeight h B) (hc : Continuous h) (x : E) :
    Tendsto (fun t => timeOU t h x) (𝓝 0) (𝓝 (h x)) := by
  let u := fun (t : ℝ) (z : E) => Real.exp (-t) • x + Real.sqrt (1-Real.exp (-t)^2) • z
  have hu (t : ℝ) : Continuous (u t) := by unfold u; fun_prop
  have hv (z : E) : Continuous (fun t => h (u t z)) := by unfold u; fun_prop
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := stdGaussian E) (l := 𝓝 (0:ℝ)) (F := fun t z => h (u t z)) (f := fun _ => h x)
    (fun _ => B) (Eventually.of_forall fun t => (hc.comp (hu t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hh.lo _)]
      exact hh.hi _)
    (integrable_const _) (Eventually.of_forall fun z => by
      simpa [u] using (hv z).tendsto 0)
  simpa only [integral_const,probReal_univ,one_smul,timeOU,ouWeight,u] using hd

theorem timeOUContinuousGap (hh : BoundedWeight h B) (hc : Continuous h) :
    Tendsto (fun t => meanGap (stdGaussian E) (timeOU t h) h) (𝓝 0) (𝓝 0) := by
  have hg (t) := gapWeight (timeOUBounded hh t) hh
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := stdGaussian E) (l := 𝓝 (0:ℝ)) (F := fun t x => ‖timeOU t h x - h x‖)
    (f := fun _ => (0:ℝ)) (fun _ => B+B)
    (Eventually.of_forall fun t => (hg t).meas.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((hg t).lo _)]
      exact (hg t).hi _)
    (integrable_const _) (Eventually.of_forall fun x => by
      simpa using ((timeOUContinuous hh hc x).sub_const (h x)).norm)
  simpa only [integral_zero,meanGap] using hd

theorem approximateWeight (hh : BoundedWeight h B) {ε : ℝ} (he : 0 < ε) :
    ∃ (g : E → ℝ) (C : ℝ), Continuous g ∧ BoundedWeight g C ∧
      meanGap (stdGaussian E) h g ≤ ε := by
  let μ := stdGaussian E
  obtain ⟨g,hg,hi⟩ := (weightIntegrable hh μ).exists_boundedContinuous_integral_sub_le he
  have hu : BoundedWeight (fun x => ‖g x‖) ‖g‖ :=
    ⟨g.continuous.norm.measurable,fun _ => norm_nonneg _,g.norm_coe_le_norm⟩
  refine ⟨_,_,g.continuous.norm,hu,le_trans ?_ hg⟩
  refine integral_mono (weightIntegrable (gapWeight hh hu) μ)
    ((weightIntegrable hh μ).sub hi).norm fun x => ?_
  change ‖h x - ‖g x‖‖ ≤ ‖h x - g x‖
  rw [Real.norm_eq_abs]
  have hn := abs_norm_sub_norm_le (h x) (g x)
  rwa [show ‖h x‖ = h x from (Real.norm_eq_abs _).trans (abs_of_nonneg (hh.lo _))] at hn

end
end TrimmedKeyl487
