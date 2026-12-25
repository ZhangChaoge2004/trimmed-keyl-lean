import Papers.TrimmedKeyl487.RowFraction
import Papers.TrimmedKeyl487.FrameLikelihood
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem ascProductReal (d n : ℕ) :
    (∏ j ∈ Finset.range n, ((d:ℝ)+j)) = (d.ascFactorial n : ℝ) := by
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  simp only [Nat.cast_add]

omit [NeZero b] in
theorem rowBinomial (n : ℕ) (hb : b ≤ d) :
    sectorDim (rowLabel d n) b = (n+b-1).choose n := by
  have hd := (Nat.cast_ne_zero (R:=ℝ)).mpr (sectorDimensionPos (rowLabel d n)).ne'
  have he : (sectorDim (rowLabel d n) b : ℝ)/(sectorDim (rowLabel d n) d : ℝ) =
      ((n+b-1).choose n : ℝ)/(sectorDim (rowLabel d n) d : ℝ) := by
    rw [rowFraction n hb,div_eq_mul_inv _ (sectorDim (rowLabel d n) d : ℝ),rowFractionOne]
    rw [Finset.prod_div_distrib,Finset.prod_div_distrib,ascProductReal,ascProductReal,
      ← Nat.cast_one (R:=ℝ),ascProductReal,Nat.one_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul,add_comm b n]
    ring
  exact_mod_cast (div_left_inj' hd).mp he

end
end TrimmedKeyl487
