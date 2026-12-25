import Papers.TrimmedKeyl487.LiftBook
import Papers.TrimmedKeyl487.BookSuccess

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s H n d a r : ℕ} {ε δ F : ℝ} {Y : Type} [MeasurableSpace Y]

def codeKet (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) : PureVector (Fin (s+m) × Fin s) :=
  matrixKet (codeAmplitude (64*ε) x)
    (codeStateValid (hs.trans_le hsm) hs (codeScale he hu).2.2.1 x).2.1

theorem purifiedBook (M : GeneralPOVM Y (Word d n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (hr : s ≤ r) (hf : (s:ℝ) ≤ F) (hd : s+m ≤ d)
    (hH : 0 < H) (ha : H ≤ a) (he : 0 < ε) (hu : ε ≤ 1/1024) (hδ : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ) :
    ∃ E : POVM (Fin H) (TensorPower (Fin (s+m) × Fin s) n),
      (2/3:ℝ) ≤ (∑ i, (((codeKet hs hsm he hu (C.word i)).tensorPower n).state.matrix *
        E.effects i).trace.re) / (H:ℝ) := by
  obtain ⟨E,hE⟩ := uniformBookSuccess M C hs hsm hr hf hd hH ha he hu hδ hm
  refine ⟨liftBook s E,?_⟩
  refine hE.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Complex.re (liftBookTrace E (codeAmplitude (64*ε) (C.word i))
    (codeStateValid (hs.trans_le hsm) hs (codeScale he hu).2.2.1 (C.word i)).2.1 i).symm

end
end TrimmedKeyl487
