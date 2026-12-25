import Papers.TrimmedKeyl487.OUTime

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B s κ : ℝ}

def shiftDensity (κ : ℝ) (h : E → ℝ) (x : E) := (h x + κ)/(1+κ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shiftDensityBounds (hh : BoundedWeight h B) (hk : 0 ≤ κ) :
    BoundedWeight (shiftDensity κ h) (max B 1) ∧
      ∀ x, κ/(1+κ) ≤ shiftDensity κ h x := by
  unfold shiftDensity
  refine ⟨⟨(hh.meas.add_const _).div_const _,fun x =>
    div_nonneg (add_nonneg (hh.lo x) hk) (by positivity),fun x => ?_⟩,fun x => ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 1+κ)]
    nlinarith [hh.hi x,le_max_left B 1,le_max_right B 1]
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (hh.lo x)) (by positivity)

omit [BorelSpace E] in
theorem shiftDensityMass (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (hk : 0 ≤ κ) :
    (∫ x, shiftDensity κ h x ∂stdGaussian E) = 1 := by
  unfold shiftDensity
  rw [integral_div,integral_add (weightIntegrable hh _) (integrable_const _),hm]
  simpa using div_self (show (1:ℝ)+κ ≠ 0 by positivity)

theorem timeOUFloor {c : ℝ} (hh : BoundedWeight h B) (hl : ∀ x, c ≤ h x) (s : ℝ) (x : E) :
    c ≤ timeOU s h x := by
  let u : E → E := fun z => Real.exp (-s) • x + Real.sqrt (1-Real.exp (-s)^2) • z
  have hu : Measurable u := measurable_const.add (measurable_id.const_smul _)
  have hi := weightIntegrable (weightComp hh hu) (stdGaussian E)
  change c ≤ ∫ z, h (u z) ∂stdGaussian E
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const c) hi (fun z => hl (u z))

theorem regularDensity (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (hs : 0 ≤ s) (hk : 0 < κ) :
    let g := timeOU s (shiftDensity κ h)
    BoundedWeight g (max B 1) ∧ (∫ x, g x ∂stdGaussian E) = 1 ∧
      0 < κ/(1+κ) ∧ (∀ x, κ/(1+κ) ≤ g x) ∧
      (∀ x, 0 < g x) ∧
      Filter.Tendsto (fun u => weightEntropy (stdGaussian E) (timeOU u g))
        Filter.atTop (nhds 0) := by
  obtain ⟨hb,hl⟩ := shiftDensityBounds hh hk.le
  have hg := timeOUBounded hb s
  have h1 := (timeOUMass hb hs).trans (shiftDensityMass hh hm hk.le)
  have hp : 0 < κ/(1+κ) := by positivity
  have hf := timeOUFloor hb hl s
  exact ⟨hg,h1,hp,hf,fun x => hp.trans_le (hf x),boundedOUEndpoint hg h1⟩

end
end TrimmedKeyl487
