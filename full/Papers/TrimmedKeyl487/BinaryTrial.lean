import Papers.TrimmedKeyl487.FixedTest

open MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem binaryOfFiniteEvent {S : Set Ω} (hs : MeasurableSet S)
    (hf : klDiv P Q ≠ ∞) (hp : 0 < P.real S) (hq : Q.real S < 1) :
    0 < Q.real S ∧ binaryKL (P.real S) (Q.real S) ≤ (klDiv P Q).toReal := by
  classical
  let f : Ω → Bool := S.piecewise (fun _ => true) (fun _ => false)
  have hm : Measurable f := Measurable.piecewise hs measurable_const measurable_const
  have hc : f ⁻¹' {true} = S := by
    ext x
    by_cases hx : x ∈ S <;> simp [f,Set.piecewise,hx]
  let K := Kernel.deterministic f hm
  have hr (μ : Measure Ω) : (K ∘ₘ μ).real {true} = μ.real S := by
    rw [show K = Kernel.deterministic f hm from rfl,Measure.deterministic_comp_eq_map hm,
      measureReal_def,Measure.map_apply hm (measurableSet_singleton _),hc]
    rfl
  have hle := klDiv_comp_right_le P Q K
  have hfin := ne_top_of_le_ne_top hf hle
  have hn : 0 < (K ∘ₘ Q).real {true} := by
    rcases (measureReal_nonneg : 0 ≤ (K ∘ₘ Q).real {true}).eq_or_lt with h|h
    · exact (hfin (boolNull _ _ (hp.trans_eq (hr P).symm) h.symm)).elim
    · exact h
  have hh := ENNReal.toReal_mono hf hle
  rw [boolKLEq _ _ hfin hn ((hr Q).trans_lt hq),hr P,hr Q] at hh
  exact ⟨hn.trans_eq (hr Q),hh⟩

theorem binaryOfFiniteTrial (K : Kernel Ω B) [IsMarkovKernel K] {S : Set (Ω × B)}
    (hs : MeasurableSet S) (hf : klDiv P Q ≠ ∞)
    (hp : 0 < (P ⊗ₘ K).real S) (hq : (Q ⊗ₘ K).real S < 1) :
    0 < (Q ⊗ₘ K).real S ∧
      binaryKL ((P ⊗ₘ K).real S) ((Q ⊗ₘ K).real S) ≤ (klDiv P Q).toReal := by
  rw [← klDiv_compProd_left P Q K] at hf ⊢
  exact binaryOfFiniteEvent _ _ hs hf hp hq

end
end TrimmedKeyl487
