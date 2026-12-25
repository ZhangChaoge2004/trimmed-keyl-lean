import Papers.TrimmedKeyl487.GoodTwoTails

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

theorem halfQueryEvents (hρ : ρ.trace = 1) (hn : 0 < n) (A : CMatrix (Fin d))
    (ε : ℝ) (z : Outcome d n) :
    let e := TKBounds.queryError decoder ρ A z
    let f := TKBounds.queryError decoder ρ (halfQuery A) z
    e = 2*f ∧ (ε < |e| ↔ ε/2 < |f|) ∧ (ε < e ↔ ε/2 < f) ∧ (ε < -e ↔ ε/2 < -f) := by
  dsimp only
  rw [halfError hρ hn A z,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨by ring,?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

omit [NeZero d] in
theorem halfQueryBudget (ha : A.IsHermitian)
    (hf : ((centered A)ᴴ * centered A).trace.re ≤ F) :
    0 ≤ (halfQuery A * halfQuery A).trace.re ∧
      (halfQuery A * halfQuery A).trace.re ≤ F/4 := by
  refine ⟨querySquareNonneg (halfStar ha),?_⟩
  rw [halfFrobenius ha]
  exact div_le_div_of_nonneg_right hf (by norm_num)

end
end TrimmedKeyl487
