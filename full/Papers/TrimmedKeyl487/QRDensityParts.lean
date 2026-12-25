import Papers.TrimmedKeyl487.QRProjectorParts

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
local instance {s : ℕ} : MeasurableSpace (FlagUnitary s) := borel _
local instance {s : ℕ} : BorelSpace (FlagUnitary s) := ⟨rfl⟩
local instance {s : ℕ} [NeZero s] : CompactSpace (FlagUnitary s) := TKBounds.flagUnitaryCompact s
local instance {s : ℕ} [NeZero s] : IsProbabilityMeasure (flagHaar s) := TKBounds.flagHaarProbability s
variable [NeZero d]

theorem qrDensityParts (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g)
    (i j : ModelIndex h) :
    (∫ U, g U * deriv (fun s => keylDensity h (flagCurve hb U s)) 0 i j ∂flagHaar d) =
    -(∫ U, (flagCurveDerivative hb g U + g U * qrDivergence B U) *
      keylDensity h U i j ∂flagHaar d) := by
  have he (U : FlagUnitary d) := (qrDensityVelocity h U hb).deriv
  simp only [he]
  simp only [qrDensityProjector,Matrix.smul_apply,smul_eq_mul]
  have hm (a b : ℂ) : a * ((Fintype.card (ModelIndex h) : ℂ) * b) =
      (Fintype.card (ModelIndex h) : ℂ) * (a * b) := by ring
  simp only [hm,integral_const_mul,qrProjectorParts h hb hg,mul_neg]

end
end TrimmedKeyl487
