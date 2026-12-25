import Papers.TrimmedKeyl487.FirstMax
import Papers.TrimmedKeyl487.CodeGap

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s H a : ℕ} {F ε : ℝ}

def bookList (C : MatrixBook m s H) (a : ℕ) (i : Fin a) : CMatrix (Fin (s+m)) :=
  if h : i.val < H then codeQuery (C.word ⟨i.val,h⟩) else 0

theorem bookListFirst (C : MatrixBook m s H) (ha : H ≤ a) (i : Fin H) :
    bookList C a (Fin.castLE ha i) = codeQuery (C.word i) := by
  simp [bookList,i.isLt]

theorem bookListZero (C : MatrixBook m s H) (i : Fin a) (hi : H ≤ i.val) :
    bookList C a i = 0 := by
  simp [bookList,not_lt.mpr hi]

theorem bookListProps (C : MatrixBook m s H) (hm : 0 < m) (hf : (s:ℝ) ≤ F)
    (i : Fin a) :
    (bookList C a i).IsHermitian ∧ ‖bookList C a i‖ ≤ 1 ∧
    (bookList C a i).trace = 0 ∧ (bookList C a i * bookList C a i).trace.re ≤ F := by
  unfold bookList
  split
  · exact bookQueries C hm hf _
  · have hf0 : 0 ≤ F := (Nat.cast_nonneg _).trans hf
    simp [Matrix.isHermitian_zero,hf0]

def bookPick [NeZero H] (ha : H ≤ a) (z : Fin a → ℝ) : Fin H :=
  firstMax fun i => z (Fin.castLE ha i)

theorem bookPickMeas [NeZero H] (ha : H ≤ a) : Measurable (bookPick ha) :=
  firstMaxMeas.comp (show Measurable (fun z : Fin a → ℝ => fun i : Fin H => z (Fin.castLE ha i))
    from Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE ha i))

theorem bookPickCorrect [NeZero H] (ha : H ≤ a) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024) (i : Fin H) :
    closeEstimates ε (fun j => (codeState (64*ε) (C.word i) * bookList C a j).trace.re) ⊆
      bookPick ha ⁻¹' {i} := by
  intro z hz
  change bookPick ha z = i
  by_contra hn
  let j := bookPick ha z
  have hi := hz (Fin.castLE ha i)
  have hj := hz (Fin.castLE ha j)
  simp only [bookListFirst] at hi hj
  have hmax : z (Fin.castLE ha i) ≤ z (Fin.castLE ha j) :=
    firstMaxSpec (fun l => z (Fin.castLE ha l)) i
  obtain ⟨_,_,_,h2,h6⟩ := codeScale he hu
  have hg := codeGap C hs hsm he (show i ≠ j from Ne.symm hn)
  linarith only [h2,h6,hg,hmax,(abs_le.mp hi).1,(abs_le.mp hj).2]

end
end TrimmedKeyl487
