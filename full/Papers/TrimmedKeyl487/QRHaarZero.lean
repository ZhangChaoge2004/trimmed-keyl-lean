import Papers.TrimmedKeyl487.QRFixedDerivative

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

theorem qrHaarZero (hy : star Y = -Y) {a F : FlagUnitary d → ℂ}
    (ha : flagRegular a) (hF : flagRegular F) :
    (∫ U : FlagUnitary d, deriv (fun s =>
      a (U * flagRotation Y hy s) * F (U * flagRotation Y hy s)) 0 ∂flagHaar d) = 0 := by
  obtain ⟨f,hf,he⟩ := flagExtension ha
  obtain ⟨g,hg,hi⟩ := flagExtension hF
  refine Eq.trans ?_ (TKBounds.unitaryHaarProductRule Y hy f g hf hg)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have h := ((qrFixedDerivative hy U hf).mul (qrFixedDerivative hy U hg)).deriv
  have hz : flagRotation Y hy 0 = 1 := by apply Subtype.ext; simp [flagRotation]
  simpa only [he,hi,hz,mul_one] using! h

end
end TrimmedKeyl487
