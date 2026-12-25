import Papers.TrimmedKeyl487.TwoStates
import Mathlib.Analysis.CStarAlgebra.Matrix

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

def swapQuery : CMatrix (Fin 2) :=
  fun i j => if i = j then 0 else ((Real.sqrt 2)⁻¹ : ℝ)

theorem swapHermitian : swapQuery.IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [conjTranspose_apply,swapQuery,h,eq_comm]

theorem swapQueryTrace : swapQuery.trace = 0 := by
  simp [Matrix.trace,swapQuery]

theorem swapSquare : swapQuery*swapQuery = (1/2:ℝ) • (1 : CMatrix (Fin 2)) := by
  have h : ((Real.sqrt 2)⁻¹:ℝ) * (Real.sqrt 2)⁻¹ = 1/2 := by
    rw [← mul_inv,← sq,Real.sq_sqrt (by norm_num),one_div]
  have h' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [one_div] at h
    simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
      using congrArg Complex.ofReal h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,swapQuery,Matrix.smul_apply,
      Complex.real_smul,h']

theorem swapSquareTrace : (swapQuery*swapQuery).trace = 1 := by
  rw [swapSquare,trace_smul,trace_one,Fintype.card_fin,Complex.real_smul]
  norm_num

theorem swapNorm : ‖swapQuery‖ = 1/Real.sqrt 2 ∧ ‖swapQuery‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self swapQuery
  rw [swapHermitian.eq,swapSquare,norm_smul,norm_one,Real.norm_eq_abs,abs_of_pos (by norm_num)] at hh
  have hq : (1/Real.sqrt 2)^2 = 1/2 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hn := norm_nonneg swapQuery
  constructor
  · apply (pow_left_inj₀ hn (by positivity) (by decide : 2 ≠ 0)).mp
    rw [hq,sq,← hh,mul_one]
  · nlinarith

theorem swapRead (x y : ℝ) (h : x^2+y^2 = 1) :
    ((twoVector x y h).state.matrix * swapQuery).trace.re = Real.sqrt 2*x*y := by
  simp only [Matrix.trace,Fin.sum_univ_two,diag_apply,Matrix.mul_apply,
    PureVector.state_matrix_apply,twoVector,swapQuery,ite_true,one_ne_zero,zero_ne_one,
    ite_false,Complex.star_def,Complex.conj_ofReal,mul_zero,zero_add,add_zero,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*x*y) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

end
end TrimmedKeyl487
