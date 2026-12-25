import Papers.TrimmedKeyl487.OUPositive

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouFarPoint (x z : E) : Tendsto (fun t => ouPoint t x z) atTop (𝓝 z) := by
  have ha := Real.tendsto_exp_neg_atTop_nhds_zero
  have hb := ((ha.pow 2).const_sub (1:ℝ)).sqrt
  have he := (ha.smul_const x).add (hb.smul_const z)
  have hs (t : ℝ) : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  simp only [ouPoint,hs]
  simpa using he

theorem ouFarMean (hh : BoundedWeight h B) (hc : Continuous h) (x : E) :
    Tendsto (fun t => timeOU t h x) atTop (𝓝 (∫ z, h z ∂stdGaussian E)) := by
  have he : (fun t => timeOU t h x) = fun t => ∫ z, h (ouPoint t x z) ∂stdGaussian E :=
    funext fun t => timeOUFormula t h x
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun t => (ouSectionBound hh t x).meas.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => ?_) (integrable_const _)
    (Eventually.of_forall fun z => (hc.tendsto z).comp (ouFarPoint x z))
  rw [Real.norm_eq_abs,abs_of_nonneg (hh.lo _)]
  exact hh.hi _

theorem ouFarEntropy (hh : BoundedWeight h B) (hc : Continuous h)
    (hm : (∫ z, h z ∂stdGaussian E) = 1) :
    Tendsto (fun t => weightEntropy (stdGaussian E) (timeOU t h)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => entropyIntegrand (timeOU t h x)) (f := fun _ => (0:ℝ))
    (μ := stdGaussian E) (l := atTop) (fun _ => K)
    (Eventually.of_forall fun t => (weightEntropyIntegrable (timeOUBounded hh t) _).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => hK _
      ⟨(timeOUBounded hh t).lo x,(timeOUBounded hh t).hi x⟩) (integrable_const _)
    (Eventually.of_forall fun x => by
      have hl := ouFarMean hh hc x
      rw [hm] at hl
      simpa [entropyIntegrand,Function.comp_def] using
        (Real.continuous_mul_log.tendsto 1).comp hl)
  simpa only [integral_zero,weightEntropy] using ht

end
end TrimmedKeyl487
