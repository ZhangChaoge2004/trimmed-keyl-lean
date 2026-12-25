import Papers.TrimmedKeyl487.SignCode

open Matrix Classical
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

structure MatrixBook (m s H : ℕ) where
  word : Fin H → SignWord m s
  bounded : ∀ i, ‖signMat (word i)‖ ≤ 10
  cross : ∀ i j, i ≠ j → ((signMat (word i))ᵀ * signMat (word j)).trace ≤ (s:ℝ)/2
  distinct : Function.Injective (fun i => signMat (word i))

variable {m s H a : ℕ}

theorem matrixBookCard (C : MatrixBook m s H) :
    (Finset.univ.image (fun i => signMat (C.word i))).card = H := by
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_fin]

theorem randomBook (hs : 0 < s) (hsm : s ≤ m) (hk : 8 ≤ m*s) :
    finiteChance (fun x : Fin (bookSize (m*s)) → GoodWord m s =>
      ∃ i j, i < j ∧ highTrace (x i,x j)) ≤
      2 * (bookSize (m*s):ℝ)^2 * Real.exp (-(↑(m*s):ℝ)/8) ∧
    2 * (bookSize (m*s):ℝ)^2 * Real.exp (-(↑(m*s):ℝ)/8) ≤
      2 * Real.exp (-3*↑(m*s)/32) ∧ 2 * Real.exp (-3*↑(m*s)/32) < 1 := by
  have : Nonempty (GoodWord m s) :=
    chanceNonempty _ (lt_trans (by norm_num) (goodSignMass (hs.trans_le hsm) hsm))
  have h := bookFailure hs hsm hk
  exact ⟨(anyPairLaw _ _).trans h.1,h.2⟩

theorem codePacking (hs : 0 < s) (hsm : s ≤ m) (hk : 8 ≤ m*s) (ha : 1 ≤ a)
    (hl : (↑(m*s):ℝ) ≤ Real.log a) :
    1 ≤ bookSize (m*s) ∧ bookSize (m*s) ≤ a ∧
    (1/2:ℝ)*Real.exp (↑(m*s)/64) ≤ bookSize (m*s) ∧
    Nonempty (MatrixBook m s (bookSize (m*s))) := by
  obtain ⟨X,hb,hc,hi⟩ := signCode hs hsm hk
  refine ⟨(bookFloor _).1,bookLe ha hl,(bookFloor _).2.2,⟨X,hb,?_,hi⟩⟩
  intro i j hij
  have h := (div_le_iff₀ (by positivity)).mp (hc i j hij)
  linarith

end
end TrimmedKeyl487
