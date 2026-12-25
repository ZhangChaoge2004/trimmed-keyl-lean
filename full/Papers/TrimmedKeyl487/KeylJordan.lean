import Papers.TrimmedKeyl487.KeylWeighted

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (sectorGenerator flagConjugate qrTangent)
theorem flagRegularContinuous {g : FlagUnitary d → ℂ} (hg : flagRegular g) :
    Continuous g := by
  obtain ⟨f,hf,he⟩ := flagExtension hg
  rw [← show (fun U : FlagUnitary d => f U.val) = g from funext he]
  exact hf.continuous.comp continuous_subtype_val

theorem flagVelocityContinuous (B : CMatrix (Fin d)) :
    Continuous (fun U : FlagUnitary d => qrTangent (flagConjugate B U.val)) := by
  have hu : Continuous (fun U : FlagUnitary d => flagConjugate B U.val) :=
    (continuous_subtype_val.star.mul continuous_const).mul continuous_subtype_val
  apply continuous_pi; intro i; apply continuous_pi; intro j
  have hij : Continuous (fun U : FlagUnitary d => flagConjugate B U.val i j) :=
    (TKBounds.flagEntryCLM i j).continuous.comp hu
  by_cases h1 : j < i
  · simpa [qrTangent,h1] using hij
  · by_cases h2 : i < j
    · simp only [qrTangent,h1,h2,↓reduceIte]
      exact continuous_neg.comp hij
    · simp [qrTangent,h1,h2,continuous_const]

theorem flagDerivativeContinuous {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {g : FlagUnitary d → ℂ} (hg : flagRegular g) : Continuous (flagCurveDerivative hb g) := by
  obtain ⟨f,hf,he⟩ := flagExtension hg
  rw [← extensionFree hb g hf he]
  exact ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val).clm_apply
    (continuous_subtype_val.mul (flagVelocityContinuous B))

theorem keylJordan [NeZero d] {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {g q : FlagUnitary d → ℂ} (hg : Continuous g) (hq : Continuous q)
    (he : sectorGenerator h B * flagMoment h g + flagMoment h g * sectorGenerator h B =
      flagMoment h q) :
    modelGen h B * keylWeighted h g + keylWeighted h g * modelGen h B = keylWeighted h q := by
  have ht := congrArg Matrix.conjTranspose (genOnBasis h hb)
  rw [conjTranspose_mul,conjTranspose_mul,TKBounds.sectorGeneratorSelfAdjoint h B hb.eq,
    (modelGenStar h hb).eq] at ht
  rw [keylWeightedIntegral h g hg,keylWeightedIntegral h q hq,← he,
    Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc (modelBasis h)ᴴ (sectorGenerator h B),
    ht]
  simp only [Matrix.mul_assoc,genOnBasis h hb]

end
end TrimmedKeyl487
