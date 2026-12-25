import Papers.TrimmedKeyl487.OUSmooth

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem ouPositiveSmoothing (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) (x : E) :
    0 < timeOU t h x := by
  refine lt_of_le_of_ne ((timeOUBounded hh t).lo x) ?_
  intro hz
  have hb := ouSectionBound hh t x
  have hn : (∫ z, ouSection h t x z ∂stdGaussian E) = 0 :=
    (timeOUFormula t h x).symm.trans hz.symm
  have ha := (integral_eq_zero_iff_of_nonneg hb.lo (weightIntegrable hb _)).mp hn
  have he (y : E) : timeOU t h y = 0 := by
    have hr := timeOUTranslate hh.meas ht x (y-x)
    rw [add_comm x,sub_add_cancel] at hr
    rw [hr]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ha] with z hz'
    change ouSection h t x z = 0 at hz'
    unfold ouSection at hz'
    rw [hz',mul_zero]
    rfl
  have h1 := (timeOUMass hh ht.le).trans hm
  simp [he] at h1

end
end TrimmedKeyl487
