import Papers.TrimmedKeyl487.GeometricRatio
import Papers.TrimmedKeyl487.TestInformation

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487

variable {Y : Type} [MeasurableSpace Y] {d r N a : ℕ} {F ε δ K : ℝ}

theorem combinedAfterBoost (M : GeneralPOVM Y (Word d (401*N)))
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hdim : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε ((1/65536)*δ))
    (hprecision : Real.log (2*a/δ)/ε^2 ≤ K*N) :
    rate r F (Real.log (2*a/δ)) ε ≤ (K + max (10^6*K) (16*16777216*401))*N := by
  have hL := (logSixBound ha hd hu).2
  have hL0 := (logSixBound ha hd hu).1.trans hL
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine lowerFromPrecisionAndInformation hr' hF (by linarith) he hprecision fun hp => ?_
  obtain ⟨hp',_,_⟩ := largeScale hF hL he hs hp
  obtain ⟨f,R,u,_,_,_,h2,h4,hR,hRr,hRf,hu0,hRu,hfl,hc,ht⟩ :=
    effectiveDimensions hr' hF hp' hp
  have hmd : 2*f ≤ d := by exact_mod_cast h2.trans hdim
  have hrk : R ≤ r := by exact_mod_cast hRr
  obtain ⟨T⟩ := fixedGaussian M ha he hs hd hu hm f R h2 hmd hR hrk hRf ht
  have hi := testInformation T ha hd hu
  refine ⟨f,R,u,h4,?_,hu0,hRu,hfl,hc,?_⟩
  · exact_mod_cast (show 0 < R from hR)
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hi

theorem lowerAfterBoost (M : GeneralPOVM Y (Word d (401*N)))
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hdim : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hm : fixedSuccess M r a F ε ((1/65536)*δ))
    (hK : 0 < K) (hprecision : Real.log (2*a/δ)/ε^2 ≤ K*N) :
    0 < (K + max (10^6*K) (16*16777216*401))⁻¹ ∧
    (K + max (10^6*K) (16*16777216*401))⁻¹ * (Real.log (2*a/δ)/ε^2 +
      min (Real.sqrt (r * F * Real.log (2*a/δ)) / ε)
        ((F * Real.log (2*a/δ) / ε^2)^(2/3:ℝ))) ≤ N := by
  have hv : 0 < K + max (10^6*K) (16*16777216*401) := by positivity
  exact ⟨inv_pos.mpr hv,(inv_mul_le_iff₀ hv).mpr
    (combinedAfterBoost M hr ha hF hdim he hs hd hu hm hprecision)⟩

end TrimmedKeyl487
