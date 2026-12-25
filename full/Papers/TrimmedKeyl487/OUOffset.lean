import Papers.TrimmedKeyl487.OUFisher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

def ouOffset (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem ouOffsetPositive (n : ℕ) : 0 < ouOffset n := by
  unfold ouOffset
  positivity

theorem ouOffsetAntitone : Antitone ouOffset := by
  intro i j hij
  unfold ouOffset
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hij) _)

theorem ouOffsetLimit : Tendsto ouOffset atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouOffsetDeriv (h : E → ℝ) (κ : ℝ) (x : E) :
    fderiv ℝ (shiftDensity κ h) x = (1+κ)⁻¹ • fderiv ℝ h x := by
  have he : shiftDensity κ h = (1+κ)⁻¹ • (fun y => h y + κ) := by
    funext y
    simp [shiftDensity,div_eq_mul_inv,mul_comm]
  rw [he,fderiv_const_smul_field,Pi.smul_apply,fderiv_add_const]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouZeroDerivative (hh : BoundedWeight h B) {x : E} (hx : h x = 0) :
    fderiv ℝ h x = 0 := by
  have hl : IsLocalMin h x := Eventually.of_forall fun y => hx.le.trans (hh.lo y)
  exact hl.fderiv_eq_zero

end
end TrimmedKeyl487
