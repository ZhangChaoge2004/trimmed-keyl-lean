import Papers.TrimmedKeyl487.QRColumnSmooth

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

theorem qrResidualSmooth (ha : IsUnit A) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun M => gramSchmidt ℂ (qrColumns M) i) A := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [qrResidualStep (i:=i)]
    apply (qrColumnSmooth i).contDiffAt.sub
    apply ContDiffAt.sum
    intro j hj
    have hv := ih j (Finset.mem_Iio.mp hj)
    have hn : (‖gramSchmidt ℂ (qrColumns A) j‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (qrResidualNe ha j))
    have hc : ContDiffAt ℝ ∞ (fun M => (‖gramSchmidt ℂ (qrColumns M) j‖ : ℂ)) A :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp A (hv.norm ℂ (qrResidualNe ha j))
    exact ((hv.inner ℂ (qrColumnSmooth i).contDiffAt).mul
      ((hc.pow 2).inv (pow_ne_zero _ hn))).smul hv

end
end TrimmedKeyl487
