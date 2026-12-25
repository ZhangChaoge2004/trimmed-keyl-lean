import Papers.TrimmedKeyl487.QRVelocity

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

theorem qrRDUpper : (qrRD B U).IsUpperTriangular := by
  intro i j hij
  have he : (fun s => qrRPath B U s i j) = fun _ => 0 :=
    funext fun s => (qrPathForm B U s).2.1 hij
  have hv := qrRVelocityEntry B U i j
  rw [he] at hv
  exact hv.unique (hasDerivAt_const 0 (0:ℂ))

theorem qrRDReal (i : Fin d) : (qrRD B U i i).im = 0 := by
  have he : (fun s => (qrRPath B U s i i).im) = fun _ => 0 := by
    funext s
    obtain ⟨r,_,hr⟩ := (qrPathForm B U s).2.2.1 i
    rw [hr,Complex.ofReal_im]
  have hv : HasDerivAt (fun s => (qrRPath B U s i i).im) (qrRD B U i i).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (qrRVelocityEntry B U i i)
  rw [he] at hv
  exact hv.unique (hasDerivAt_const 0 (0:ℝ))

end
end TrimmedKeyl487
