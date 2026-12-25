import Papers.TrimmedKeyl487.Upper
import Papers.TrimmedKeyl487.Lower

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance 2000] Matrix.instMeasurableSpace
variable {d n M r : ℕ} [NeZero d] {F ε δ : ℝ}

def recordEstimates (A : Fin M → CMatrix (Fin d)) (z : Outcome d n) :=
  fun i => (decoder z * A i).trace.re

omit [NeZero d] in
theorem recordEstimatesMeas (A : Fin M → CMatrix (Fin d)) :
    Measurable (recordEstimates (n:=n) A) :=
  by
    apply Measurable.of_eval
    intro i
    have hc : Continuous (fun B : CMatrix (Fin d) => (B * A i).trace.re) := by
      unfold Matrix.trace
      fun_prop
    exact hc.measurable.comp decoderMeasurable

theorem sameTarget {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (hn : 1 ≤ n)
    (A : Fin M → CMatrix (Fin d)) (ha : validList F A) (ε : ℝ) :
    (recordEstimates (n:=n) A) ⁻¹' closeEstimates ε (fun i => (ρ * A i).trace.re) =
      simultaneous (n:=n) ρ A ε := by
  ext z
  change (∀ i, |(decoder z * A i).trace.re - (ρ * A i).trace.re| ≤ ε) ↔
    ∀ i, ‖(decoder z * A i).trace - (ρ * A i).trace‖ ≤ ε
  refine forall_congr' fun i => ?_
  have ht := traceRealPair (decoderProperties hn (Nat.pos_of_ne_zero (NeZero.ne d)) z).1 (ha i).1
  have hr := traceRealPair hp.isHermitian (ha i).1
  rw [← ht,← hr,Complex.ofReal_re,Complex.ofReal_re,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem sameRecordLaw {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (n : ℕ) :
    stateBorn (trimmedPOVM d n) hp = recordLaw hp n := by
  ext S hs
  rw [stateBornValue _ hp hs,protocolBorn hp hs]

theorem upperFixed (hn : 1 ≤ n) (hm : 1 ≤ M) (hf : 0 ≤ F) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : 0 < δ) (hl : δ < 1)
    (hb : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n) :
    fixedSuccess (trimmedPOVM d n) r M F ε δ := by
  intro A ha
  refine ⟨Kernel.deterministic (recordEstimates (n:=n) A) (recordEstimatesMeas A),
    inferInstance,?_⟩
  intro ρ hp ht hr
  rw [Measure.deterministic_comp_eq_map (recordEstimatesMeas A),
    map_measureReal_apply (recordEstimatesMeas A) (closeEstimatesMeas _ _),
    sameTarget hp hn A ha,sameRecordLaw]
  exact (protocolAccuracy hp hn hm ht hr A (fun i => (ha i).1) (fun i => (ha i).2.1)
    (fun i => (ha i).2.2) he hu hd hl hf hb).2.1

end
end TrimmedKeyl487
