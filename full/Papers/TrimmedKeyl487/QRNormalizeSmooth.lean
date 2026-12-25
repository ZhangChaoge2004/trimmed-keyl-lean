import Papers.TrimmedKeyl487.QRResidualSmooth

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

theorem qrNormalizeSmooth (ha : IsUnit A) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun M => gramSchmidtNormed ℂ (qrColumns M) i) A := by
  have hv := qrResidualSmooth ha i
  have hn : (‖gramSchmidt ℂ (qrColumns A) i‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (qrResidualNe ha i))
  have hc : ContDiffAt ℝ ∞ (fun M => (‖gramSchmidt ℂ (qrColumns M) i‖ : ℂ)) A :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp A (hv.norm ℂ (qrResidualNe ha i))
  exact (hc.inv hn).smul hv

end
end TrimmedKeyl487
