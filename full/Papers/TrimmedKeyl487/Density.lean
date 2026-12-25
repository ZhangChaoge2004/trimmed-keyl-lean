import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory Set Filter Topology
namespace TrimmedKeyl487
noncomputable section

variable {Y E : Type} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem vectorDensity (M : VectorMeasure Y E) (μ : Measure Y) [IsFiniteMeasure μ]
    (ha : M ≪ᵥ μ.toENNRealVectorMeasure) :
    ∃ f : Y → E, Measurable f ∧ Integrable f μ ∧
      ∀ s : Set Y, MeasurableSet s → (∫ x in s, f x ∂μ) = M s := by
  let b := Module.finBasis ℝ E
  let m : Fin (Module.finrank ℝ E) → SignedMeasure Y :=
    fun i => M.mapRange (b.coord i).toAddMonoidHom (b.coord i).continuous_of_finiteDimensional
  have hc (i) : m i ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hs
    change b.coord i (M s) = 0
    rw [ha hs,map_zero]
  let g := fun i y => (m i).rnDeriv μ y • b i
  have hg (i) : Integrable (g i) μ := ((m i).integrable_rnDeriv μ).smul_const _
  refine ⟨fun y => ∑ i, g i y,?_,integrable_finsetSum _ (fun i _ => hg i),?_⟩
  · exact Finset.measurable_fun_sum _ fun i _ => ((m i).measurable_rnDeriv μ).smul measurable_const
  · intro s hs
    rw [integral_finsetSum _ (fun i _ => (hg i).integrableOn)]
    refine Eq.trans ?_ (b.sum_repr (M s))
    apply Finset.sum_congr rfl
    intro i _
    have he := congrArg (fun v : SignedMeasure Y => v s)
      ((m i).withDensityᵥ_rnDeriv_eq μ (hc i))
    change μ.withDensityᵥ ((m i).rnDeriv μ) s = _ at he
    rw [withDensityᵥ_apply ((m i).integrable_rnDeriv μ) hs] at he
    unfold g
    rw [integral_smul_const,he]
    rfl

theorem closedOfAverages {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → E} {C : Set E}
    (hm : Measurable f) (hi : Integrable f μ) (hc : IsClosed C)
    (hav : ∀ s : Set Y, MeasurableSet s → μ s ≠ 0 → (⨍ y in s, f y ∂μ) ∈ C) :
    ∀ᵐ y ∂μ, f y ∈ C := by
  have hs : ∀ᵐ z ∂(μ.map f), z ∈ (μ.map f).support := Measure.support_mem_ae
  filter_upwards [ae_of_ae_map hm.aemeasurable hs] with y hy
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro r hr
  let B := Metric.closedBall (f y) (r/2)
  let s := f ⁻¹' B
  have hb : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hms : MeasurableSet s := hm hb
  have hn : μ s ≠ 0 := by
    have hp := (Measure.mem_support_iff_forall _).mp hy B (Metric.closedBall_mem_nhds _ (half_pos hr))
    rw [Measure.map_apply hm hb] at hp
    exact hp.ne'
  have hs' : ∀ᵐ x ∂μ.restrict s, f x ∈ B := ae_restrict_mem hms
  have hx := (convex_closedBall (f y) (r/2)).set_average_mem Metric.isClosed_closedBall
    hn (measure_ne_top _ _) hs' hi.integrableOn
  refine ⟨_,hav s hms hn,?_⟩
  rw [dist_comm]
  exact (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr)

end
end TrimmedKeyl487
