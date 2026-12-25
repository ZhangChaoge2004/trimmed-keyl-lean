import Papers.TrimmedKeyl487.PairSampling
import Papers.TrimmedKeyl487.BookSize

open Matrix Classical
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

abbrev GoodWord (m s : ℕ) := {x : SignWord m s // goodSign x}

def highTrace (p : GoodWord m s × GoodWord m s) : Prop :=
  (1/2:ℝ) < ((signMat p.1.val)ᵀ * signMat p.2.val).trace / (s:ℝ)

theorem bookFailure (hs : 0 < s) (hsm : s ≤ m) (hk : 8 ≤ m*s) :
    ((bookSize (m*s)).choose 2:ℝ) * finiteChance (highTrace (m := m) (s := s)) ≤
      2 * (bookSize (m*s):ℝ)^2 * Real.exp (-(↑(m*s):ℝ)/8) ∧
    2 * (bookSize (m*s):ℝ)^2 * Real.exp (-(↑(m*s):ℝ)/8) ≤
      2 * Real.exp (-3*↑(m*s)/32) ∧ 2 * Real.exp (-3*↑(m*s)/32) < 1 := by
  have h := goodTraceTail (hs.trans_le hsm) hs hsm
  exact ⟨(mul_le_mul_of_nonneg_left h (by positivity)).trans (pairCountBudget _).1,
    (pairCountBudget _).2,pairCountSmall hk⟩

theorem signCrossSymm (x y : SignWord m s) :
    ((signMat x)ᵀ * signMat y).trace = ((signMat y)ᵀ * signMat x).trace := by
  rw [signTrace,signTrace]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem signCode (hs : 0 < s) (hsm : s ≤ m) (hk : 8 ≤ m*s) :
    ∃ X : Fin (bookSize (m*s)) → SignWord m s,
      (∀ i, ‖signMat (X i)‖ ≤ 10) ∧
      (∀ i j, i ≠ j → ((signMat (X i))ᵀ * signMat (X j)).trace / (s:ℝ) ≤ 1/2) ∧
      Function.Injective (fun i => signMat (X i)) := by
  have : Nonempty (GoodWord m s) :=
    chanceNonempty _ (lt_trans (by norm_num) (goodSignMass (hs.trans_le hsm) hsm))
  obtain ⟨h1,h2,h3⟩ := bookFailure hs hsm hk
  obtain ⟨x,hx⟩ := avoidPairs (bookSize (m*s)) highTrace (h1.trans_lt (h2.trans_lt h3))
  have hp (i j) (hij : i ≠ j) :
      ((signMat (x i).val)ᵀ * signMat (x j).val).trace / (s:ℝ) ≤ 1/2 := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact le_of_not_gt (hx i j h)
    rw [signCrossSymm]
    exact le_of_not_gt (hx j i h)
  refine ⟨fun i => (x i).val,fun i => (x i).property,hp,?_⟩
  intro i j h
  by_contra hij
  have hb := hp i j hij
  change signMat (x i).val = signMat (x j).val at h
  rw [h,signSelf (hs.trans_le hsm),div_self (by positivity)] at hb
  norm_num at hb

end
end TrimmedKeyl487
