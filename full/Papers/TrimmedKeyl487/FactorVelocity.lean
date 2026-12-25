import Papers.TrimmedKeyl487.FlowFactor

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem factorVelocity {A : CMatrix (Fin d)} (ha : A.IsHermitian) {t : ℝ} (ht : t < 1) :
    HasDerivAt (flowFactor h A) ((-1/2:ℝ) • (flowGenerator h A t * flowFactor h A t)) t := by
  let S := modelGen h A
  let T := modelGen h (A*A)
  let a := fun s : ℝ => -s/2
  let b := fun s : ℝ => -TKBounds.sectorEta s / 2
  let X := exp (a t • S)
  let Y := exp (b t • T)
  have hx : HasDerivAt a (-1/2) t := by
    simpa [a] using (hasDerivAt_id t).neg.div_const 2
  have hy : HasDerivAt b (-etaSlope t/2) t := (etaSlopeDerivative ht).neg.div_const 2
  have hu := ((hasDerivAt_exp_smul_const' S (a t)).scomp t hx).mul
    ((hasDerivAt_exp_smul_const' T (b t)).scomp t hy)
  have hc : X*T = T*X := ((flowCommute h ha).smul_left (a t)).exp_left.eq
  have he : flowFactor h A = (fun s => exp (a s • S) * exp (b s • T)) :=
    funext (flowFactorSplit h ha)
  rw [he]
  apply hu.congr_deriv
  change ((-1/2:ℝ) • (S*X))*Y + X*((-etaSlope t/2) • (T*Y)) =
    (-1/2:ℝ) • ((S+etaSlope t • T)*(X*Y))
  rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc X T Y,hc,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  module

theorem factorRightVelocity {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt (flowFactor h A) ((-1/2:ℝ) • (flowFactor h A t * flowGenerator h A t)) t := by
  rw [← (factorCommute h ha t).eq]
  exact factorVelocity h ha ht

end
end TrimmedKeyl487
