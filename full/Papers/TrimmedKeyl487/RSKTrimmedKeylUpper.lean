import Papers.TrimmedKeyl487.RSKProtocolAccuracy

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

theorem rskTrimmedKeylUpper (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ E : GeneralPOVM (Outcome d n) (Word d n),
      Measurable (decoder (d:=d) (n:=n)) ∧
      (∀ z : Outcome d n, (decoder z).IsHermitian ∧ (decoder z).trace = 1) ∧
      (∀ m : ℕ, Measurable (fun p : Outcome d n × (Fin m → CMatrix (Fin d)) =>
        fun i => (decoder p.1 * p.2 i).trace.re)) ∧
      ∀ ρ : CMatrix (Fin d), ρ.PosSemidef → ρ.trace = 1 →
        ∃ μ : Measure (Outcome d n), IsProbabilityMeasure μ ∧
          (∀ S, MeasurableSet S → μ.real S = (E.effect S * tensorPowMatrix ρ n).trace.re) ∧
          (∀ v : ℕ, μ.real {z | v ≤ jCount z} ≤ (1/8 : ℝ)^v) ∧
          ∀ (r M : ℕ) (ε δ F : ℝ) (A : Fin M → CMatrix (Fin d)),
            ρ.rank ≤ r → 1 ≤ M → 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 → 0 ≤ F →
            (∀ i, (A i).IsHermitian) → (∀ i, ‖A i‖ ≤ 1) →
            (∀ i, ((centered (A i))ᴴ * centered (A i)).trace.re ≤ F) →
            256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n →
            MeasurableSet (simultaneous (n:=n) ρ A ε) ∧
            1-δ ≤ μ.real {z | ∀ i, ‖(decoder z * A i).trace - (ρ * A i).trace‖ ≤ ε} ∧
            1-δ ≤ (E.effect (simultaneous ρ A ε) * tensorPowMatrix ρ n).trace.re := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine ⟨trimmedPOVM d n,decoderMeasurable,decoderProperties hn hd,listJointMeasurable,?_⟩
  intro ρ hp ht
  refine ⟨recordLaw hp n,recordProbability hp n ht,fun _ hs => protocolBornReal hp hs,
    rskRecordPower hp ht n,?_⟩
  intro r M ε δ F A hr hm hε hε1 hδ hδ1 hF ha hb hf hbudget
  exact rskProtocolAccuracy hp hn hm ht hr A ha hb hf hε hε1 hδ hδ1 hF hbudget

end
end TrimmedKeyl487
