import Papers.TrimmedKeyl487.KeylFlow

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem constantWeighted : keylWeighted h (fun _ => 1) = 1 := by
  simpa only [Complex.ofReal_one] using (realWeighted h (fun _ => 1)).trans (keylNormalized h)

theorem donationMean {B : CMatrix (Fin d)} (hb : B.IsHermitian) :
    keylMoment h (TKBounds.sectorRead h B) = modelGen h B := by
  have he := keylFlow h hb (g:=fun _ => 1)
    (restrictRegular (f:=fun _ => 1) contDiff_const) (fun _ _ => rfl)
  have hd (U : FlagUnitary d) : flagCurveDerivative hb (fun _ => 1) U = 0 := by
    simp [flagCurveDerivative]
  have hr (U : FlagUnitary d) :
      TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val =
      (TKBounds.sectorRead h B U : ℂ) := by
    have hc (i : Fin d) : ((TKBounds.donationCoefficient h i).re:ℂ) =
        TKBounds.donationCoefficient h i := by rw [TKBounds.donationEndpoints]; simp
    simp [TKBounds.sectorRead,TKBounds.weightedFlagRead,Complex.mul_re,Complex.ofReal_sum,hc]
  simp only [constantWeighted,Matrix.one_mul,hd,hr,mul_one,sub_zero] at he
  ext i j
  have hx := congrArg (fun M => M i j) he
  simp only [Matrix.add_apply,keylWeighted,mul_assoc,integral_const_mul] at hx
  change (∫ U, (TKBounds.sectorRead h B U : ℂ) * keylDensity h U i j ∂TKBounds.flagHaar d) = _
  linear_combination -hx / 2

end
end TrimmedKeyl487
