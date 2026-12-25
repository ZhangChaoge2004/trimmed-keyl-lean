import Papers.TrimmedKeyl487.RSKLossLaw

open QIT QIT.TensorPower Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskPhysicalTailStrict {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (n v : ℕ) (hv : 0 < v) :
    lossMass ρ n (cutoff d n) v < (4/7 : ℝ) * (1/8 : ℝ)^v := by
  rw [rskLossLaw hp ht]
  exact rskWordTailStrict _ (fun i => hp.eigenvalues_nonneg i) (rskSpectrumSum _ ht) n v hv

theorem rskPhysicalTail {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (n v : ℕ) (hv : 0 < v) :
    lossMass ρ n (cutoff d n) v ≤ (1/8 : ℝ)^v := by
  rw [rskLossLaw hp ht]
  exact rskWordTail _ (fun i => hp.eigenvalues_nonneg i) (rskSpectrumSum _ ht) n v hv

theorem rskGreeneTail {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (n v : ℕ) (hv : 0 < v) :
    ((∑ a ∈ lossSet d n (cutoff d n) v, labelProjection (physicalBlocks d n) a) *
      tensorPowMatrix ρ n).trace.re ≤ (8:ℝ)^(-(v:ℤ)) := by
  rw [rskLabelEvent hp ht,← rskShapeEvent hp ht,_root_.zpow_neg,zpow_natCast,← inv_pow,← one_div]
  exact rskPhysicalTail hp ht n v hv

end TrimmedKeyl487
