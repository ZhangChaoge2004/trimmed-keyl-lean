import Papers.TrimmedKeyl487.StrongAverage
import Papers.TrimmedKeyl487.FixedList
import Papers.TrimmedKeyl487.Boosted

open QIT MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {a f R n d r m : ℕ} {Y : Type} [MeasurableSpace Y] {ε δ F c : ℝ}

theorem fixedFamily (E : GeneralPOVM Y (Word d n)) (hp : fixedSuccess E r a F ε c) :
    ∃ D : (Fin a → CMatrix (Fin d)) → Kernel Y (Fin a → ℝ),
      (∀ A, IsMarkovKernel (D A)) ∧
      ∀ A, validList F A → listAccuracy E r ε c A (D A) := by
  have hh (A : Fin a → CMatrix (Fin d)) :
      ∃ K : Kernel Y (Fin a → ℝ), IsMarkovKernel K ∧
        (validList F A → listAccuracy E r ε c A K) := by
    by_cases ha : validList F A
    · obtain ⟨D,hD,hd⟩ := hp A ha
      exact ⟨D,hD,fun _ => hd⟩
    · exact ⟨Kernel.deterministic (fun _ => 0) measurable_const,inferInstance,
        fun h => (ha h).elim⟩
  choose D hD hd using hh
  exact ⟨D,hD,hd⟩

def readOriginal (n : ℕ) (h : m ≤ d) (D : (Fin a → CMatrix (Fin d)) → Kernel Y (Fin a → ℝ))
    (y : Fin a → CMatrix (Fin m)) : Kernel (Record m n Y) (Fin a → ℝ) :=
  (D (fun i => plantedQuery h (y i))).comap Prod.snd measurable_snd

theorem readOriginalMarkov (n : ℕ) (h : m ≤ d)
    (D : (Fin a → CMatrix (Fin d)) → Kernel Y (Fin a → ℝ))
    (hD : ∀ A, IsMarkovKernel (D A)) (y : Fin a → CMatrix (Fin m)) :
    IsMarkovKernel (readOriginal n h D y) := by
  unfold readOriginal
  infer_instance

theorem readOriginalExact [NeZero m] [NeZero f]
    (E : GeneralPOVM Y (Word d n)) (t : f < m) (k : R ≤ f) (hR : 0 < R)
    (hr : R ≤ r) (h : m ≤ d) (hf : (m:ℝ) ≤ F)
    (D : (Fin a → CMatrix (Fin d)) → Kernel Y (Fin a → ℝ))
    (hp : ∀ A, validList F A → listAccuracy E r ε c A (D A)) :
    exactTrial (restrictPOVM h E) t k hR h (readOriginal n h D) ε c := by
  intro q y hy
  rw [readOriginal,paddedOutput]
  obtain ⟨hρ,htr,_⟩ := plantedStateProperties k t hR q.1
  exact hp _ (plantedListValid h (NeZero.pos _) hf hy) _
    (zeroPadPositive h hρ) ((zeroPadTrace h _).trans htr)
    (by rw [zeroPadRank,plantedStateRank k t hR]; exact hr)

end
end TrimmedKeyl487
