import QIT.Core.POVMProbability
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import QIT.Util.TensorPower

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder ENNReal NNReal
namespace TrimmedKeyl487
noncomputable section
variable {n N M : ℕ} {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
variable [MeasurableSpace Y] (E : POVM Y I) (ρ : State I)

def localLaw : Measure Y :=
  (PMF.ofFintype (fun y => (E.prob ρ y : ℝ≥0∞))
    (by rw [← ENNReal.ofNNReal_finsetSum,E.sum_prob,ENNReal.coe_one])).toMeasure

theorem localProbability : IsProbabilityMeasure (localLaw E ρ) := by
  unfold localLaw
  infer_instance

attribute [instance] localProbability

variable [MeasurableSingletonClass Y]

theorem localAtom (y : Y) :
    localLaw E ρ {y} = ENNReal.ofReal (ρ.matrix * E.effects y).trace.re := by
  rw [localLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply,← E.prob_eq_trace_re,ENNReal.ofReal_coe_nnreal]

theorem localMean (w : Y → ℝ) :
    (∫ z, w z ∂localLaw E ρ) =
      (ρ.matrix * (∑ z, (w z : ℂ) • E.effects z)).trace.re := by
  rw [integral_fintype Integrable.of_finite,Matrix.mul_sum,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [measureReal_def,localAtom,← E.prob_eq_trace_re,ENNReal.toReal_ofReal (by positivity),
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    E.prob_eq_trace_re,mul_comm]

end
end TrimmedKeyl487
