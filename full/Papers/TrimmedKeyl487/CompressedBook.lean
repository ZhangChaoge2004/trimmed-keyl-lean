import Papers.TrimmedKeyl487.TensorLift
import Papers.TrimmedKeyl487.LevelKet

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s H n d a r : ℕ} {ε δ F : ℝ} {Y : Type} [MeasurableSpace Y]

def levelIso (m : ℕ) (hs : 0 < s) : ReferenceIsometry (Level m s) (BookSpace m s) :=
  ⟨levelFrame m s,levelFrameIso m hs⟩

theorem compressedTrace (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (E : POVM (Fin H) (TensorPower (BookSpace m s) n)) (x : SignWord m s) (i : Fin H) :
    (((levelKet hs hsm he hu x).tensorPower n).state.matrix *
      (E.compressByIsometry ((levelIso m hs).tensorPower n).matrix
        ((levelIso m hs).tensorPower n).isometry).effects i).trace.re =
      (((codeKet hs hsm he hu x).tensorPower n).state.matrix * E.effects i).trace.re :=
  compressPureTest E (levelIso m hs) (levelKet hs hsm he hu x) (codeKet hs hsm he hu x)
    (levelImage hs hsm he hu x) i

theorem compressedBook (M : GeneralPOVM Y (Word d n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (hr : s ≤ r) (hf : (s:ℝ) ≤ F) (hd : s+m ≤ d)
    (hH : 0 < H) (ha : H ≤ a) (he : 0 < ε) (hu : ε ≤ 1/1024) (hδ : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ) :
    ∃ E : POVM (Fin H) (TensorPower (Level m s) n),
      (2/3:ℝ) ≤ (∑ i, (((levelKet hs hsm he hu (C.word i)).tensorPower n).state.matrix *
        E.effects i).trace.re) / (H:ℝ) := by
  obtain ⟨E,hE⟩ := purifiedBook M C hs hsm hr hf hd hH ha he hu hδ hm
  let V := (levelIso m hs).tensorPower n
  refine ⟨E.compressByIsometry V.matrix V.isometry,hE.trans_eq ?_⟩
  congr 1
  exact Finset.sum_congr rfl fun i _ => (compressedTrace hs hsm he hu E (C.word i) i).symm

end
end TrimmedKeyl487
