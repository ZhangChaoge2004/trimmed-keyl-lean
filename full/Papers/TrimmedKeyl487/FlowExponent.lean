import Papers.TrimmedKeyl487.FlowInequality

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

def flowExponent (A : CMatrix (Fin d)) (t : ℝ) :=
  t • modelGen h A + TKBounds.sectorEta t • modelGen h (A*A)

theorem flowCommute {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    Commute (modelGen h A) (modelGen h (A*A)) := by
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  exact modelGenCommute h ha hb (by show A*(A*A) = A*A*A; rw [Matrix.mul_assoc])

omit [NeZero d] in
theorem flowExponentStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (flowExponent h A t).IsHermitian := by
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  rw [IsHermitian,flowExponent,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    (modelGenStar h ha).eq,(modelGenStar h hb).eq,star_trivial,star_trivial]

theorem exponentDriftCommute {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    Commute (flowGenerator h A t) (flowExponent h A t) := by
  have hc := flowCommute h ha
  exact ((((Commute.refl _).smul_right t).add_right (hc.smul_right _))).add_left
    (((hc.symm.smul_right _).add_right ((Commute.refl _).smul_right _)).smul_left _)

end
end TrimmedKeyl487
