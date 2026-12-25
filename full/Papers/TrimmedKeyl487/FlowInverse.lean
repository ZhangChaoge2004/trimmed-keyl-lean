import Papers.TrimmedKeyl487.FlowAntitone


open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]


def flowInverse (A : CMatrix (Fin d)) (t : ℝ) :=
  exp ((1/2:ℝ) • flowExponent h A t)

omit [NeZero d] in
theorem flowInverseStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (flowInverse h A t).IsHermitian := by
  change star (exp ((1/2:ℝ) • flowExponent h A t)) = _
  rw [star_exp,star_smul,star_trivial,show star (flowExponent h A t) = _ from
    (flowExponentStar h ha t).eq]
  rfl

omit [NeZero d] in
theorem flowInverseCancel (A : CMatrix (Fin d)) (t : ℝ) :
    flowInverse h A t * flowFactor h A t = 1 ∧
    flowFactor h A t * flowInverse h A t = 1 := by
  let X := (1/2:ℝ) • flowExponent h A t
  have he : flowFactor h A t = exp (-X) := by rw [flowFactor,neg_div,neg_smul]
  rw [he]
  change exp X * exp (-X) = 1 ∧ exp (-X) * exp X = 1
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,add_neg_cancel,neg_add_cancel]
  simp

omit [NeZero d] in
theorem flowInverseSquare (A : CMatrix (Fin d)) (t : ℝ) :
    flowInverse h A t * flowInverse h A t = exp (flowExponent h A t) := by
  rw [flowInverse,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
    add_halves,one_smul]

end
end TrimmedKeyl487
