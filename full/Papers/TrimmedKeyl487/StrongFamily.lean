import Papers.TrimmedKeyl487.ExactTrial

open QIT MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {a f R N d r n : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {ε δ F : ℝ}

theorem strongFamily (E : GeneralPOVM Y (Word d N)) (hR : 0 < R) (k : R ≤ f) (hr : R ≤ r)
    (h : 2*f ≤ d) (hf : (↑(2*f):ℝ) ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R) (hm : fixedSuccess E r a F ε δ) :
    let E' := repeatedPOVM E 401
    ∃ D : (Fin a → CMatrix (Fin d)) → Kernel (Fin 401 → Y) (Fin a → ℝ),
      (∀ A, IsMarkovKernel (D A)) ∧
      (∀ A, validList F A → listAccuracy E' r ε ((1/65536)*δ) A (D A)) ∧
      3/256 - 2*(1/65536)*δ <
        (strongAverage (restrictPOVM h E') (show f < 2*f by omega) k hR
          (readOriginal (401*N) h D) ε).toReal := by
  obtain ⟨D,hD,hp⟩ := fixedFamily _ (amplify401 E hd hu hm)
  have t : f < 2*f := by omega
  exact ⟨D,hD,hp,strongAverageBound _ hR k h he hs hd hu ht _
    (readOriginalMarkov _ h D hD)
    (readOriginalExact _ t k hR hr h hf D hp)⟩

def originalOnTrial (n : ℕ) (h : 2*f ≤ d)
    (D : Kernel (Y × (Fin a → CMatrix (Fin d))) (Fin a → ℝ)) :=
  D.comap (fun p : Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f))) =>
    (p.1.2,fun i => plantedQuery h (p.2 i))) (by
      refine measurable_fst.snd.prodMk (Measurable.of_eval fun i => ?_)
      exact (plantedContinuous h).measurable.comp ((measurable_pi_apply i).comp measurable_snd))

theorem strongOriginal (E : GeneralPOVM Y (Word d n)) (hR : 0 < R) (k : R ≤ f) (hr : R ≤ r)
    (h : 2*f ≤ d) (hf : (↑(2*f):ℝ) ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ht : Real.log (2*a/δ)/ε^2 ≤ (f:ℝ)*R)
    (D : Kernel (Y × (Fin a → CMatrix (Fin d))) (Fin a → ℝ)) [IsMarkovKernel D]
    (hp : ∀ A, validList F A → listAccuracy E r ε ((1/65536)*δ) A (D.sectL A)) :
    let μ := plantedLaw (Fin a) (restrictPOVM h E) (show f < 2*f by omega) R (256*ε) ⊗ₘ
      Kernel.prodMkLeft (Fin a) (originalOnTrial n h D)
    1/128 < 3/256 - 2*(1/65536)*δ ∧
    3/256 - 2*(1/65536)*δ < μ.real (strongEvent ε _ (Fin a)) ∧
      μ.real (strongEvent ε _ (Fin a)) ≤ μ.real (pickEvent ε _ (Fin a)) := by
  let K := originalOnTrial n h D
  have hK : IsMarkovKernel K := by unfold K originalOnTrial; infer_instance
  have hh : K.sectL = readOriginal n h D.sectL := by
    funext y
    ext z S _
    rfl
  refine strongProbability (restrictPOVM h E) hR k h he hs hd hu ht K ?_
  rw [hh]
  exact readOriginalExact E _ k hR hr h hf D.sectL hp

end
end TrimmedKeyl487
