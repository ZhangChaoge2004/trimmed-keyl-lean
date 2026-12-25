import Papers.TrimmedKeyl487.FlagDerivative

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)}

open TKBounds (sectorGenerator rawFlagRead weightedFlagRead donationCoefficient)
variable {k : ℕ} [NeZero d] (h : Fin k → Fin (d+1))

theorem groupRaw (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hc : flagRegular g) :
    sectorGenerator h B * flagMoment h g + flagMoment h g * sectorGenerator h B =
    flagMoment h (fun U => 2 * rawFlagRead h B U.val * g U - flagCurveDerivative hb g U) := by
  obtain ⟨f,hf,he⟩ := flagExtension hc
  have hp := ambientRaw h B hb f hf
  simp only [he] at hp
  rw [← extensionFree hb g hf he]
  exact hp

theorem groupFlow (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hc : flagRegular g)
    (hg : stableOnRows h g) :
    sectorGenerator h B * flagMoment h g + flagMoment h g * sectorGenerator h B =
    flagMoment h (fun U => 2 * weightedFlagRead (donationCoefficient h) B U.val * g U -
      flagCurveDerivative hb g U) := by
  obtain ⟨f,hf,he⟩ := flagExtension hc
  have hp := ambientFlow h B hb f hf (by simpa only [he] using hg)
  simp only [he] at hp
  rw [← extensionFree hb g hf he]
  exact hp

end
end TrimmedKeyl487
