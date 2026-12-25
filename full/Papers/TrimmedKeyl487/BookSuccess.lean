import Papers.TrimmedKeyl487.BookMeasurement

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s H n d a r : ℕ} {ε δ F : ℝ} {Y : Type} [MeasurableSpace Y]

theorem bookMeasurement (M : GeneralPOVM Y (Word d n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (hr : s ≤ r) (hf : (s:ℝ) ≤ F) (hd : s+m ≤ d)
    (hH : 0 < H) (ha : H ≤ a) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hm : fixedSuccess M r a F ε δ) :
    ∃ E : POVM (Fin H) (Word (s+m) n), ∀ i,
      1-δ ≤ (tensorPowMatrix (codeState (64*ε) (C.word i)) n * E.effects i).trace.re := by
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero (s+m) := ⟨by omega⟩
  have hA := bookListProps (a := a) C (hs.trans_le hsm) hf
  obtain ⟨D,hD,hacc⟩ := paddedSuccess M hd hm (A := bookList C a)
    (fun j => (hA j).1) (fun j => (hA j).2.1) (fun j => (hA j).2.2.1)
    (fun j => (hA j).2.2.2)
  obtain ⟨E,hE⟩ := decodeOutput (restrictPOVM hd M) D ha
  refine ⟨E,fun i => ?_⟩
  obtain ⟨hp,ht,hk⟩ := codeStateValid (hs.trans_le hsm) hs (codeScale he hu).2.2.1 (C.word i)
  rw [← hE _ hp ht]
  let := stateBornProb (restrictPOVM hd M) hp ht
  exact (hacc _ hp ht (hk.trans hr)).trans
    (measureReal_mono (bookPickCorrect ha C hs hsm he hu i))

theorem uniformBookSuccess (M : GeneralPOVM Y (Word d n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (hr : s ≤ r) (hf : (s:ℝ) ≤ F) (hd : s+m ≤ d)
    (hH : 0 < H) (ha : H ≤ a) (he : 0 < ε) (hu : ε ≤ 1/1024) (hδ : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ) :
    ∃ E : POVM (Fin H) (Word (s+m) n),
      (2/3:ℝ) ≤ (∑ i, (tensorPowMatrix (codeState (64*ε) (C.word i)) n *
        E.effects i).trace.re) / (H:ℝ) := by
  obtain ⟨E,hE⟩ := bookMeasurement M C hs hsm hr hf hd hH ha he hu hm
  refine ⟨E,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (show (2/3:ℝ) ≤ 1-δ by linarith).trans (hE i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (H:ℝ)] using hh

end
end TrimmedKeyl487
