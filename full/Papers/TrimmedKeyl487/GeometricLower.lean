import Papers.TrimmedKeyl487.Boosted
import Papers.TrimmedKeyl487.CombinedRate

open QIT MeasureTheory
namespace TrimmedKeyl487

variable {Y : Type} [MeasurableSpace Y] {d r N a : ℕ} {F ε δ K : ℝ}

theorem lowerFromPrecision (M : GeneralPOVM Y (Word d N))
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hdim : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε δ)
    (hK : 0 < K) (hprecision : Real.log (2*a/δ)/ε^2 ≤ K*N) :
    0 < (K + max (10^6*K) (16*16777216*401))⁻¹ ∧
    (K + max (10^6*K) (16*16777216*401))⁻¹ * (Real.log (2*a/δ)/ε^2 +
      min (Real.sqrt (r * F * Real.log (2*a/δ)) / ε)
        ((F * Real.log (2*a/δ) / ε^2)^(2/3:ℝ))) ≤ N :=
  lowerAfterBoost (repeatedPOVM M 401) hr ha hF hdim he hs hd hu
    (amplify401 M hd hu hm) hK hprecision

end TrimmedKeyl487
