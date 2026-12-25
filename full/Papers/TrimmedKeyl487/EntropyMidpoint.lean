import Papers.TrimmedKeyl487.EntropyFuse

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} {B a b c : ℝ}

theorem entropyStepCore (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * entropyCurve μ h (a+b) b ≤
      weightEntropy μ (fun x => h (Real.sqrt (a+(b+b)) • x)) + entropyCurve μ h a (b+b) := by
  obtain ⟨hi,he⟩ := entropyFuse hμ (gaussShiftWeight hh μ b) ha hb
  obtain ⟨hj,hf⟩ := entropyFuse hμ hh ha (add_nonneg hb hb)
  have hk := weightEntropyIntegrable (scaledWeight (gaussShiftWeight hh μ (b+b)) a) μ
  have hu := integral_mono (hi.const_mul 2) (hj.add hk)
    (fun x => entropyPairShift hμ hh hb (Real.sqrt a • x))
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,integral_add hj hk,he,hf] at hu
  exact hu

theorem entropyStep (hμ : stableBlend μ) (hh : BoundedWeight h B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * entropyCurve μ h (a+b) (b+c) ≤
      entropyCurve μ h (a+(b+b)) c + entropyCurve μ h a (b+b+c) := by
  have he := entropyStepCore hμ (gaussShiftWeight hh μ c) ha hb
  have h1 : gaussShift μ b (gaussShift μ c h) = gaussShift μ (b+c) h :=
    funext (gaussShiftAdd hμ hh hb hc)
  have h2 : gaussShift μ (b+b) (gaussShift μ c h) = gaussShift μ (b+b+c) h :=
    funext (gaussShiftAdd hμ hh (add_nonneg hb hb) hc)
  unfold entropyCurve at he
  rw [h1,h2] at he
  exact he

theorem entropyMidpoint (hμ : stableBlend μ) (hh : BoundedWeight h B)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 * entropyCurve μ h ((x+y)/2) (1-(x+y)/2) ≤
      entropyCurve μ h x (1-x) + entropyCurve μ h y (1-y) := by
  have he := entropyStep hμ hh hx (show 0 ≤ (y-x)/2 by linarith) (sub_nonneg.mpr hy)
  rw [show x + (y-x)/2 = (x+y)/2 by ring,
      show (y-x)/2 + (1-y) = 1-(x+y)/2 by ring,
      show x + ((y-x)/2 + (y-x)/2) = y by ring,
      show (y-x)/2 + (y-x)/2 + (1-y) = 1-x by ring,add_comm (entropyCurve μ h y _)] at he
  exact he

end
end TrimmedKeyl487
