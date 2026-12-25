import Papers.TrimmedKeyl487.FactorVelocity

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

def flowResidual (A : CMatrix (Fin d)) (t : ℝ) :=
  flowSlope h A t - (1/2:ℝ) •
    (flowGenerator h A t * flowL h A t + flowL h A t * flowGenerator h A t) -
    (flowShift h A * etaSlope t) • flowL h A t

theorem flowResidualNonpos {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowResidual h A t ≤ 0 := by
  have he := flowInequality h ha hn ht ht1
  rw [(flowDerivative h A t).deriv] at he
  rw [flowResidual,sub_nonpos,sub_le_iff_le_add,add_comm]
  exact he

def flowScale (A : CMatrix (Fin d)) (t : ℝ) :=
  Real.exp (-flowShift h A * TKBounds.sectorEta t)

def flowIntegrated (A : CMatrix (Fin d)) (t : ℝ) :=
  flowScale h A t • (flowFactor h A t * flowL h A t * flowFactor h A t)

def flowTransport (A : CMatrix (Fin d)) (t : ℝ) :=
  flowScale h A t • (flowFactor h A t * flowResidual h A t * flowFactor h A t)

omit [NeZero d] in
theorem flowScaleDerivative (A : CMatrix (Fin d)) {t : ℝ} (ht : t < 1) :
    HasDerivAt (flowScale h A)
      (flowScale h A t * (-flowShift h A * etaSlope t)) t := by
  exact ((etaSlopeDerivative ht).const_mul (-flowShift h A)).exp

end
end TrimmedKeyl487
