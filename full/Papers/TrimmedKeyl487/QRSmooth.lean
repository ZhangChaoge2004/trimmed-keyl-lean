import Papers.TrimmedKeyl487.QRNormalizeSmooth

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrAssemble (d : ℕ) : (Fin d → EuclideanSpace ℂ (Fin d)) →L[ℝ] CMatrix (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f i j => (f j).ofLp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem qrQSmooth (ha : IsUnit A) : ContDiffAt ℝ ∞ qrQ A := by
  have he : ContDiffAt ℝ ∞ (fun M => gramSchmidtNormed ℂ (qrColumns M)) A :=
    contDiffAt_pi.mpr (fun i => qrNormalizeSmooth ha i)
  exact (qrAssemble d).contDiff.contDiffAt.comp A he

theorem qrRSmooth (ha : IsUnit A) : ContDiffAt ℝ ∞ qrR A :=
  (((starL' ℝ : CMatrix (Fin d) ≃L[ℝ] CMatrix (Fin d)).contDiff.contDiffAt.comp A
    (qrQSmooth ha)).mul contDiffAt_id)

theorem qrSmooth (ha : IsUnit A) : ContDiffAt ℝ ∞ (fun M => (qrQ M,qrR M)) A :=
  (qrQSmooth ha).prodMk (qrRSmooth ha)

end
end TrimmedKeyl487
