import Papers.TrimmedKeyl487.QRHaarZero

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
local instance {s : ℕ} : MeasurableSpace (FlagUnitary s) := borel _
local instance {s : ℕ} : BorelSpace (FlagUnitary s) := ⟨rfl⟩
local instance {s : ℕ} [NeZero s] : CompactSpace (FlagUnitary s) := TKBounds.flagUnitaryCompact s
local instance {s : ℕ} [NeZero s] : IsProbabilityMeasure (flagHaar s) := TKBounds.flagHaarProbability s
variable [NeZero d]

theorem qrScalarParts (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g) :
    (∫ U, flagCurveDerivative hb g U + qrDivergence B U * g U ∂flagHaar d) = 0 := by
  obtain ⟨f,hf,he⟩ := flagExtension hg
  rw [← extensionFree hb g hf he]
  refine Eq.trans ?_ (TKBounds.unitaryQRIntegration B hb.eq f hf)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hd (i : Fin d) : ((flagConjugate B U.val i i).re:ℂ) = flagConjugate B U.val i i :=
    Complex.conj_eq_iff_re.mp (rotatedHerm hb U i i).symm
  simp only [he,hd,qrDivergenceSum U hb,
    TKBounds.staircaseSum (fun i => flagConjugate B U.val i i)]

end
end TrimmedKeyl487
