import Papers.TrimmedKeyl487.BinaryCost
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem boolComplement :
    P.real {false} = 1 - P.real {true} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton true)]
  congr 1
  ext b
  cases b <;> simp

omit [IsProbabilityMeasure P] in
theorem boolRatio (hac : P ≪ Q) (b : Bool) (hq : 0 < Q.real {b}) :
    (P.rnDeriv Q b).toReal = P.real {b} / Q.real {b} := by
  have he := Measure.setLIntegral_rnDeriv hac {b}
  rw [lintegral_singleton] at he
  apply (eq_div_iff hq.ne').mpr
  exact (ENNReal.toReal_mul (a := P.rnDeriv Q b) (b := Q {b})).symm.trans
    (congrArg ENNReal.toReal he)

theorem boolKLEq (hf : klDiv P Q ≠ ∞) (hq : 0 < Q.real {true}) (hu : Q.real {true} < 1) :
    (klDiv P Q).toReal = binaryKL (P.real {true}) (Q.real {true}) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hf
  have hq' : 0 < Q.real {false} := (boolComplement Q).symm ▸ sub_pos.mpr hu
  rw [toReal_klDiv_of_measure_eq ha (by rw [measure_univ,measure_univ]),integral_fintype hi,Fintype.sum_bool]
  simp only [llr_def,smul_eq_mul,boolRatio P Q ha true hq,boolRatio P Q ha false hq',
    boolComplement,binaryKL]

omit [IsProbabilityMeasure P] in
theorem boolNull (hp : 0 < P.real {true}) (hq : Q.real {true} = 0) : klDiv P Q = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  have hz : Q {true} = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q {true})]
    exact (congrArg ENNReal.ofReal hq).trans ENNReal.ofReal_zero
  exact hp.ne' (by rw [measureReal_def,hac hz,ENNReal.toReal_zero])

end
end TrimmedKeyl487
