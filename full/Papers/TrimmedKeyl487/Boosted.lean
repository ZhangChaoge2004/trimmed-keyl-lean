import Papers.TrimmedKeyl487.ProductOutput
import Papers.TrimmedKeyl487.MajorityTail
import Papers.TrimmedKeyl487.Median
import Papers.TrimmedKeyl487.RepeatedPOVM
import Papers.TrimmedKeyl487.FixedList

open QIT MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section

variable {d r n a : ℕ} {F ε δ : ℝ} {Y : Type} [MeasurableSpace Y]

theorem failedRuns {x : Fin 401 → Fin a → ℝ} {v : Fin a → ℝ}
    (hf : coordinateMedian x ∉ closeEstimates ε v) :
    201 ≤ 401 - (goodRuns (closeEstimates ε v) x).card := by
  classical
  by_contra! h
  have hm : 401 < 2*(goodRuns (closeEstimates ε v) x).card := by omega
  exact hf (medianAccuracy ⟨_,hm⟩ fun j hj => (Finset.mem_filter.mp hj).2)

theorem medianGuarantee (μ : Measure (Fin a → ℝ)) [IsProbabilityMeasure μ]
    (hd : 0 < δ) (hu : δ ≤ 1/3) {v : Fin a → ℝ}
    (hp : 1-δ ≤ μ.real (closeEstimates ε v)) :
    1-(1/65536)*δ ≤ ((Measure.pi (fun _ : Fin 401 => μ)).map coordinateMedian).real
      (closeEstimates ε v) := by
  have hg := closeEstimatesMeas ε v
  have hm := coordinateMedianMeas (b := 401) hg
  have hh := majority401 μ hg hd hu hp hm.compl fun x hx => failedRuns hx
  rw [probReal_compl_eq_one_sub hm] at hh
  rw [map_measureReal_apply coordinateMedianMeas hg]
  linarith

def boostedDecoder (D : Kernel Y (Fin a → ℝ)) [IsMarkovKernel D] :
    Kernel (Fin 401 → Y) (Fin a → ℝ) :=
  Kernel.deterministic coordinateMedian coordinateMedianMeas ∘ₖ productKernel 401 D

theorem boostedMarkov (D : Kernel Y (Fin a → ℝ)) [IsMarkovKernel D] :
    IsMarkovKernel (boostedDecoder D) := by
  unfold boostedDecoder
  infer_instance

theorem amplifiedAccuracy (M : GeneralPOVM Y (Word d n)) (hd : 0 < δ) (hu : δ ≤ 1/3)
    {A : Fin a → CMatrix (Fin d)} {D : Kernel Y (Fin a → ℝ)} [IsMarkovKernel D]
    (ha : listAccuracy M r ε δ A D) :
    listAccuracy (repeatedPOVM M 401) r ε ((1/65536)*δ) A (boostedDecoder D) := by
  intro ρ hp ht hr
  let : IsProbabilityMeasure (stateBorn M hp) := stateBornProb M hp ht
  rw [boostedDecoder,← Measure.comp_assoc,Measure.deterministic_comp_eq_map coordinateMedianMeas,
    repeatedBorn,productOutput]
  exact medianGuarantee _ hd hu (ha ρ hp ht hr)

theorem amplify401 (M : GeneralPOVM Y (Word d n)) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ) :
    fixedSuccess (repeatedPOVM M 401) r a F ε ((1/65536)*δ) := by
  intro A ha
  obtain ⟨D,hD,ht⟩ := hm A ha
  exact ⟨boostedDecoder D,boostedMarkov D,amplifiedAccuracy M hd hu ht⟩

end
end TrimmedKeyl487
