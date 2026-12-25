import Papers.TrimmedKeyl487.FixedList

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d m n a r : ℕ} {F ε δ : ℝ} {Y : Type} [MeasurableSpace Y]

theorem paddedQueryValid [NeZero m] (h : m ≤ d) {A : Fin a → CMatrix (Fin m)}
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1)
    (ht : ∀ i, (A i).trace = 0) (hf : ∀ i, (A i * A i).trace.re ≤ F) :
    validList F (fun i => zeroPad h (A i)) := by
  intro i
  have hh := zeroPadStar h (ha i)
  refine ⟨hh,(zeroPadNorm h _).trans_le (hb i),?_⟩
  simp only [zeroPadTrace,ht i,zero_div,zero_smul,sub_zero,hh.eq,zeroPadMul]
  exact hf i

theorem paddedAccuracy (M : GeneralPOVM Y (Word d n)) (h : m ≤ d)
    {A : Fin a → CMatrix (Fin m)} {D : Kernel Y (Fin a → ℝ)}
    (hd : listAccuracy M r ε δ (fun i => zeroPad h (A i)) D) :
    listAccuracy (restrictPOVM h M) r ε δ A D := by
  intro ρ hp ht hr
  have ho := hd _ (zeroPadPositive h hp) ((zeroPadTrace h _).trans ht)
    ((zeroPadRank h _).trans_le hr)
  rw [restrictStateBorn]
  simpa only [zeroPadMul,zeroPadTrace] using ho

theorem paddedSuccess [NeZero m] (M : GeneralPOVM Y (Word d n)) (h : m ≤ d)
    (hm : fixedSuccess M r a F ε δ) {A : Fin a → CMatrix (Fin m)}
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1)
    (ht : ∀ i, (A i).trace = 0) (hf : ∀ i, (A i * A i).trace.re ≤ F) :
    ∃ D : Kernel Y (Fin a → ℝ), IsMarkovKernel D ∧
      listAccuracy (restrictPOVM h M) r ε δ A D := by
  obtain ⟨D,hD,hd⟩ := hm _ (paddedQueryValid h ha hb ht hf)
  exact ⟨D,hD,paddedAccuracy M h hd⟩

end
end TrimmedKeyl487
