import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

def cosineTail (y : ℝ) := 2*y*|Real.cos (Real.exp (y^2))|

def oscillatingPrimitive (y : ℝ) :=
  y^2/2 + (Real.exp (-(y^2)) * (1+Real.sin (2*Real.exp (y^2))))/4

def oscillatingRate (y : ℝ) :=
  2*y*Real.cos (Real.exp (y^2))^2 -
    y/2 * Real.exp (-(y^2)) * (1+Real.sin (2*Real.exp (y^2)))

theorem oscillatingDeriv (y : ℝ) :
    HasDerivAt oscillatingPrimitive (oscillatingRate y) y := by
  have he := (hasDerivAt_id' y).pow 2
  have hh := (he.div_const (2:ℝ)).add
    ((he.neg.exp.mul ((he.exp.const_mul 2).sin.const_add (1:ℝ))).div_const 4)
  unfold oscillatingPrimitive oscillatingRate
  convert hh using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  rw [Real.cos_two_mul]
  have hx := Real.exp_neg (y^2)
  have hp := (Real.exp_pos (y^2)).ne'
  simp only [hx]
  field_simp
  ring

theorem oscillatingLower (y : ℝ) : y^2/2 ≤ oscillatingPrimitive y := by
  have hs := Real.neg_one_le_sin (2*Real.exp (y^2))
  have ht : 0 ≤ 1+Real.sin (2*Real.exp (y^2)) := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem oscillatingRateLe {y : ℝ} (hy : 0 ≤ y) : oscillatingRate y ≤ cosineTail y := by
  have ht : 0 ≤ 1+Real.sin (2*Real.exp (y^2)) := by linarith [Real.neg_one_le_sin (2*Real.exp (y^2))]
  refine (sub_le_self _ (mul_nonneg (mul_nonneg (div_nonneg hy (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos _).le) ht)).trans ?_
  unfold cosineTail
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sq_abs]
  exact pow_le_of_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by decide : (2:ℕ) ≠ 0)

theorem cosineTailDiverges : ¬ IntegrableOn cosineTail (Ioi 0) := by
  intro hi
  let C := ∫ y in Ioi 0, cosineTail y
  let r := |C+oscillatingPrimitive 0| + 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : Ioc 0 r ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have he : (∫ y in Ioc 0 r, oscillatingRate y) = oscillatingPrimitive r - oscillatingPrimitive 0 := by
    rw [← intervalIntegral.integral_of_le hr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => oscillatingDeriv y)
      ((show Continuous oscillatingRate by unfold oscillatingRate; fun_prop).intervalIntegrable 0 r)
  have hle := integral_mono_ae
    ((show Continuous oscillatingRate by unfold oscillatingRate; fun_prop).integrableOn_Icc.mono_set
      (Ioc_subset_Icc_self (a:=0) (b:=r))) (hi.mono_set hu)
    (show ∀ᵐ y ∂volume.restrict (Ioc 0 r), oscillatingRate y ≤ cosineTail y from
      (ae_restrict_mem measurableSet_Ioc).mono fun y hy => oscillatingRateLe hy.1.le)
  rw [he] at hle
  have hc : (∫ y in Ioc 0 r, cosineTail y) ≤ C := setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
      have : 0 < (y:ℝ) := hy
      unfold cosineTail
      positivity) (Filter.Eventually.of_forall hu)
  have ht : C+oscillatingPrimitive 0 ≤ r-2 := by
    unfold r
    linarith [le_abs_self (C+oscillatingPrimitive 0)]
  nlinarith [oscillatingLower r,sq_nonneg (r-1)]

end
end TrimmedKeyl487
