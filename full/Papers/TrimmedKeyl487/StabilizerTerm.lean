import Papers.TrimmedKeyl487.StabilizerDonation

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def stableOnRows (g : FlagUnitary d → ℂ) : Prop :=
  ∀ (U : FlagUnitary d) (W : rowStabilizer h), g (U * W.val) = g U

theorem stableOnPermutations {g : CMatrix (Fin d) → ℂ} (hg : stableOnRows h (fun U => g U.val)) :
    TKBounds.EqualRowInvariant h g := by
  intro σ hs U
  exact hg U ⟨TKBounds.permFlagUnitary σ,stabilizerPermutation h σ hs⟩

attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

theorem stabilizerTerm {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {g : FlagUnitary d → ℂ} (hg : stableOnRows h g) (U : FlagUnitary d) (i j : FlagIndices h) :
    (∫ W : rowStabilizer h, TKBounds.rawFlagRead h B (U * W.val).val *
      (g (U * W.val) * TKBounds.normalizedFlagProjector h (U * W.val) i j) ∂stabilizerHaar h) =
    TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val *
      (g U * TKBounds.normalizedFlagProjector h U i j) := by
  have he (W : rowStabilizer h) := stabilizerProjector h W.property U
  simp only [hg U,he,integral_mul_const,stabilizerDonation h hb U]

end
end TrimmedKeyl487
