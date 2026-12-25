import Papers.TrimmedKeyl487.StabilizerPhase

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stabilizerProjector {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (U : FlagUnitary d) :
    TKBounds.normalizedFlagProjector h (U*W) = TKBounds.normalizedFlagProjector h U := by
  obtain ⟨χ,hχ,hphase⟩ := stabilizerPhase h hw
  ext I J
  change TKBounds.flagOuterEntry h (U.val*W.val) I J / _ =
    TKBounds.flagOuterEntry h U.val I J / _
  congr 1
  unfold TKBounds.flagOuterEntry
  rw [hphase,hphase,star_mul]
  calc
    _ = (TKBounds.flagAmplitude h U.val I * star (TKBounds.flagAmplitude h U.val J)) *
        (χ * star χ) := by ring
    _ = _ := by rw [hχ,mul_one]

theorem stabilizerCommute {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (c : Fin d → ℂ) (hc : ∀ i j, TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j →
      c i = c j) : W.val * diagonal c = diagonal c * W.val := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases hr : TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j
  · rw [hc i j hr,mul_comm]
  · rw [stabilizerEntry h hw i j hr,mul_zero,zero_mul]

end
end TrimmedKeyl487
