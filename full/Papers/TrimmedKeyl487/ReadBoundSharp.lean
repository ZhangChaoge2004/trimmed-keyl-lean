import Papers.TrimmedKeyl487.SwapLetterDerivative

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

def readBoundAt (C : ℝ) : Prop :=
  ∀ (d k : ℕ) [NeZero d] (h : Fin k → Fin (d+1)), Antitone h →
    ∀ (A : CMatrix (Fin d)) (ha : A.IsHermitian), ‖A‖ ≤ 1 →
      ∀ U : FlagUnitary d, deriv (fun s => TKBounds.sectorRead h A (flagCurve ha U s)) 0 ≤
        C * gradientEnvelope h A U

theorem readBoundSharp (C : ℝ) : readBoundAt C ↔ 2 ≤ C := by
  constructor
  · intro h
    have hh := h 2 1 (flatTwo 1) (fun _ _ _ => le_rfl)
      (pauliLetter 1) (pauliHerm 1) swapLetterNorm.le 1
    rw [swapLetterDerivative (by decide),swapLetterEnvelope (by decide)] at hh
    norm_num at hh
    linarith
  · intro hc d k _ h _ A ha hn U
    exact (readSelf h ha U).2.trans (mul_le_mul_of_nonneg_right hc
      (gradientEnvelopeNonneg h ha hn U))

theorem unitReadBoundFails : ¬ readBoundAt 1 := by
  rw [readBoundSharp]
  norm_num

end
end TrimmedKeyl487
