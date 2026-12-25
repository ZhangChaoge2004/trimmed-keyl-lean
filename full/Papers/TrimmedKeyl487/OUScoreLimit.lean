import Papers.TrimmedKeyl487.OUOffset

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fisherPointShift (h : E → ℝ) (hk : 0 < κ) (x : E) :
    fisherPoint (shiftDensity κ h) x =
      ‖fderiv ℝ h x‖^2 / ((1+κ)*(h x+κ)) := by
  have hp : 0 < 1+κ := by positivity
  rw [fisherPoint,ouOffsetDeriv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    shiftDensity,div_div_eq_mul_div,mul_pow,inv_pow,div_mul_eq_div_div]
  congr 1
  field_simp

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fisherPointIncreasing (hh : BoundedWeight h B) (x : E) :
    Monotone (fun n => fisherPoint (shiftDensity (ouOffset n) h) x) := by
  intro i j hij
  have hle := ouOffsetAntitone hij
  have h0 := hh.lo x
  have hi := ouOffsetPositive i
  have hj := ouOffsetPositive j
  dsimp only
  rw [fisherPointShift h hi,fisherPointShift h hj]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fisherPointTendsto (hh : BoundedWeight h B) (x : E) :
    Tendsto (fun n => fisherPoint (shiftDensity (ouOffset n) h) x) atTop (𝓝 (fisherPoint h x)) := by
  simp_rw [fun n => fisherPointShift h (ouOffsetPositive n) x]
  unfold fisherPoint
  by_cases hz : h x = 0
  · simp [ouZeroDerivative hh hz]
  have he := ((ouOffsetLimit.const_add (1:ℝ)).mul (ouOffsetLimit.const_add (h x)))
  simp only [add_zero,one_mul] at he
  exact tendsto_const_nhds.div he hz

end
end TrimmedKeyl487
