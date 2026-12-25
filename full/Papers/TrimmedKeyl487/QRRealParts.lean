import Papers.TrimmedKeyl487.QRRealWeight

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem qrRealParts (hb : B.IsHermitian) {g : FlagUnitary d → ℝ} (hg : qrRealRegular g)
    (hi : ∀ (U : FlagUnitary d) (W : rowStabilizer h), g (U * W.val) = g U) :
    modelGen h B * keylMoment h g + keylMoment h g * modelGen h B =
    keylMoment h (fun U => 2 * TKBounds.sectorRead h B U * g U -
      deriv (fun s => g (flagCurve hb U s)) 0) := by
  have he := qrIntegration h hb (qrRealCast hg) (fun U W => congrArg Complex.ofReal (hi U W))
  rw [realWeighted] at he
  refine he.trans (Eq.trans ?_ (realWeighted h _))
  apply congrArg (keylWeighted h)
  funext U
  rw [realDonationCast,qrRealDirection hb hg U]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]

end
end TrimmedKeyl487
