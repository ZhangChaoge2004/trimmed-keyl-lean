import Papers.TrimmedKeyl487.RoundRecord

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem flagDiscretization (d : ℕ) [NeZero d] (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∃ R : FlagUnitary d → FlagUnitary d, Measurable R ∧ (range R).Finite ∧
      Measurable (roundRecord (n:=n) R) ∧ (range (roundRecord (n:=n) R)).Finite ∧
      Measurable (decoder ∘ roundRecord (n:=n) R) ∧
      (∀ U, ‖U.val-(R U).val‖ ≤ flagMesh d (cutoff d n) n ε) ∧
      ∀ z : Outcome d n, traceNorm (decoder z - decoder (roundRecord R z)) ≤ ε/2 ∧
        ∀ A : CMatrix (Fin d), ‖A‖ ≤ 1 →
          ‖(decoder z*A).trace - (decoder (roundRecord R z)*A).trace‖ ≤ ε/2 := by
  obtain ⟨R,hm,hf,hx⟩ := flagNet d (flagMeshPos d (cutoff d n) hn he)
  exact ⟨R,hm,hf,roundRecordMeas hm,roundRecordFinite hf,
    decoderMeasurable.comp (roundRecordMeas hm),hx,
    fun z => roundDecoder hn z _ (hx z.2)⟩

end
end TrimmedKeyl487
