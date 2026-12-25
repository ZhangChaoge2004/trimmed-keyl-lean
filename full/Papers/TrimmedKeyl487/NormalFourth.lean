import Papers.TrimmedKeyl487.BlockGain
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Independence.Integration

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem expSquareFourth (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v*t^2/2)) 0 = 3*v^2 := by
  let F := fun t : ℝ => Real.exp (v*t^2/2)
  have h₁ (x : ℝ) : HasDerivAt F (v*x*F x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).const_mul v).div_const 2).exp
    convert h using 1
    dsimp [F]
    ring
  have e₁ : deriv F = fun x => v*x*F x := funext fun x => (h₁ x).deriv
  have e₂ : deriv (fun x => v*x*F x) = fun x => (v+v^2*x^2)*F x := by
    funext x
    refine Eq.trans (((hasDerivAt_id' x).const_mul v).mul (h₁ x)).deriv ?_
    try simp only [Pi.pow_apply]
    ring
  have e₃ : deriv (fun x => (v+v^2*x^2)*F x) = fun x => (3*v^2*x+v^3*x^3)*F x := by
    funext x
    refine Eq.trans (((((hasDerivAt_id' x).pow 2).const_mul (v^2)).const_add v).mul (h₁ x)).deriv ?_
    try simp only [Pi.pow_apply]
    ring
  change iteratedDeriv 4 F 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,e₁,e₂,e₃]
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (3*v^2)).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (v^3))).mul (h₁ 0)
  refine Eq.trans hd.deriv ?_
  simp [F]

theorem normalFourth (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^4) (gaussianReal 0 v) ∧
      (∫ x : ℝ, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  have h : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  refine ⟨?_,?_⟩
  · simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 4
  · change (∫ x, (id ^ 4 : ℝ → ℝ) x ∂gaussianReal 0 v) = _
    rw [← iteratedDeriv_mgf_zero h,mgf_id_gaussianReal]
    simpa only [zero_mul,zero_add] using expSquareFourth v

end
end TrimmedKeyl487
