import Papers.TrimmedKeyl487.FlowExponent

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

def flowFactor (A : CMatrix (Fin d)) (t : ℝ) :=
  exp ((-1/2:ℝ) • flowExponent h A t)

theorem factorCommute {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    Commute (flowGenerator h A t) (flowFactor h A t) :=
  ((exponentDriftCommute h ha t).smul_right (-1/2:ℝ)).exp_right

omit [NeZero d] in
theorem flowFactorStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (flowFactor h A t).IsHermitian := by
  change star (exp ((-1/2:ℝ) • flowExponent h A t)) = _
  rw [star_exp,star_smul,star_trivial,show star (flowExponent h A t) = _ from
    (flowExponentStar h ha t).eq]
  rfl

theorem flowFactorSplit {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    flowFactor h A t = exp ((-t/2) • modelGen h A) *
      exp ((-TKBounds.sectorEta t / 2) • modelGen h (A*A)) := by
  rw [flowFactor,flowExponent,smul_add,smul_smul,smul_smul,
    show (-1/2:ℝ)*t = -t/2 by ring,
    show (-1/2:ℝ)*TKBounds.sectorEta t = -TKBounds.sectorEta t/2 by ring]
  exact Matrix.exp_add_of_commute _ _ (((flowCommute h ha).smul_left _).smul_right _)

end
end TrimmedKeyl487
