import Papers.TrimmedKeyl487.BetaMoment
import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

def logOdds (x : ℝ) := Real.log (x/(1-x))

theorem logOddsMeas : Measurable logOdds := by unfold logOdds; fun_prop

theorem logOddsExp (hx : 0 < t) (hx' : t < 1) (z : ℝ) :
    Real.exp (z * logOdds t) = betaWeight z (-z) t := by
  have h := sub_pos.mpr hx'
  rw [logOdds,Real.log_div hx.ne' h.ne',betaWeight,Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos h,← Real.exp_add]
  congr 1
  ring

theorem betaLogExp (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b-t) :
    Integrable (fun x => Real.exp (t * logOdds x)) (betaMeasure a b) ∧
    mgf logOdds (betaMeasure a b) t = betaRatio a b t (-t) := by
  have he : (fun x => Real.exp (t * logOdds x)) =ᵐ[betaMeasure a b] betaWeight t (-t) :=
    (betaInterior a b).mono fun _ hx => logOddsExp hx.1 hx.2 t
  exact ⟨(betaPowerIntegrable ha hb ht hu).congr he.symm,
    (integral_congr_ae he).trans (betaPower ha hb ht hu)⟩

end
end TrimmedKeyl487
