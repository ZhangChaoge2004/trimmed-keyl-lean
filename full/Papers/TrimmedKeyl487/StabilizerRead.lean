import Papers.TrimmedKeyl487.StabilizerTrace

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stabilizerOutput {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (U : FlagUnitary d) : orbitOutput h (U*W) = orbitOutput h U := by
  have hc := stabilizerDiagonal h hw (TKBounds.donationCoefficient h) (by
    intro a b he
    simp [TKBounds.donationCoefficient,TKBounds.classAverage,TKBounds.flagRowClass,he])
  change U.val * W.val * _ * (U.val * W.val)ᴴ = _
  rw [conjTranspose_mul,Matrix.mul_assoc U.val W.val,← Matrix.mul_assoc,
    Matrix.mul_assoc U.val _ W.valᴴ,hc]
  rfl

theorem stabilizerWeight {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) (U : FlagUnitary d) :
    TKBounds.keylExponentialWeight h A t (U*W).val =
    TKBounds.keylExponentialWeight h A t U.val := by
  rw [TKBounds.keylExponentialWeight,TKBounds.keylExponentialWeight,
    ← orbitOutputRead h (U*W) ha,← orbitOutputRead h U ha,stabilizerOutput h hw U]

end
end TrimmedKeyl487
