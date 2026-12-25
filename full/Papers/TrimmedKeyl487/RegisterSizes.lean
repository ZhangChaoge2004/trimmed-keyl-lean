import Papers.TrimmedKeyl487.RatioConstants

namespace TrimmedKeyl487

variable {d r a : ℕ} {F ε δ : ℝ}

theorem registerSizes (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hdim : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hsmall : Real.log (2*a/δ) / ε^2 ≤ F * min (r:ℝ) F / 10^12) :
    let L := Real.log (2*a/δ)
    let f := ⌊F/2⌋₊
    let u := (f*(L/ε^2))^(1/3:ℝ)
    let R := ⌊min (r:ℝ) u⌋₊
    10^8 < F ∧ 2*f ≤ d ∧ ((2*f:ℕ):ℝ) ≤ F ∧ F ≤ 4*(f:ℝ) ∧
    100 < u ∧ u^3 = f*(L/ε^2) ∧ u/f < 1/2 ∧ 1 ≤ R ∧ R ≤ r ∧ 2*R ≤ f ∧
    (R:ℝ) ≤ u ∧ min (r:ℝ) u ≤ 2*R ∧
    (4/10^12:ℝ)⁻¹ ≤ f*(r:ℝ)*ε^2/L ∧ (16/10^12:ℝ)^(-2/3:ℝ) ≤ f*u*ε^2/L ∧
    128*f*min (r:ℝ) u*ε^2 ≤ 256*f*R*ε^2 ∧
    2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * R * ε^2 / 2) ≤ (1/65536)*δ := by
  have hL := (logSixBound ha hd hu).2
  obtain ⟨hp,hl,hgt⟩ := largeScale hF hL he hs hsmall
  have hF8 := hgt.trans_le hl
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  obtain ⟨f,R,u,hf,hu',hR,h2,h4,hR1,hRr,hRh,hu0,hRu,hfl,hc,hfr⟩ :=
    effectiveDimensions hr' hF hp hsmall
  have hmd : 2*f ≤ d := by exact_mod_cast (h2.trans hdim)
  have hmF : ((2*f:ℕ):ℝ) ≤ F := by simpa using h2
  have hk : 2*R ≤ f := by exact_mod_cast (show 2*(R:ℝ) ≤ f by linarith only [hRh])
  have hrk : R ≤ r := by exact_mod_cast hRr
  have h100 := cubeScale (by linarith only [h4,hF8]) hL he hs hu0 hc
  obtain ⟨_,huf,hhalf,h1,h3⟩ :=
    ratioConstants hr' hF h4 (by linarith only [hp]) hu0 hc hsmall
  rw [div_div_eq_mul_div] at h1 h3
  have hx : 128*f*min (r:ℝ) u*ε^2 ≤ 256*f*R*ε^2 := by
    linarith only [mul_le_mul_of_nonneg_right hfl (show 0 ≤ (f:ℝ)*ε^2 by positivity)]
  have ht := tailSmall ha hd hu he hfr
  dsimp only
  rw [← hf,← hu',← hR]
  exact ⟨hF8,hmd,hmF,h4,h100.1.trans_le h100.2,hc,huf.trans_lt hhalf,hR1,hrk,hk,
    hRu,hfl,h1,h3,hx,ht⟩

end TrimmedKeyl487
