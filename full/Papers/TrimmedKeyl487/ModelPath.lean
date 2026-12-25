import Papers.TrimmedKeyl487.ModelWires
import Papers.TrimmedKeyl487.Compression

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem modelGenScale (A : CMatrix (Fin d)) (a : ℂ) : modelGen h (a • A) = a • modelGen h A := by
  let e := slotOrder h rfl
  rw [← modelGeneratorWires h e,genSMul,Matrix.mul_smul,Matrix.smul_mul,modelGeneratorWires]

theorem modelExp (A : CMatrix (Fin d)) (t : ℝ) :
    modelAction h (exp (t • A)) = exp (t • modelGen h A) := by
  let e := slotOrder h rfl
  let W := modelEmbedding h e
  have he := generatorCompression (copyGenerator A _) W (modelIso h e) (fun u =>
    ⟨modelAction h (exp (u • A)),by rw [expCopyGenerator];exact modelIntertwine _ _ _⟩)
  unfold W at he
  rw [modelGeneratorWires] at he
  rw [← modelCompression h e,← expCopyGenerator]
  apply expCompression _ _ _ (modelIso h e)
  rw [Matrix.smul_mul,Matrix.mul_smul,he]

theorem unitaryGenerator (A : CMatrix (Fin d)) :
    HasDerivAt (fun t : ℝ => modelAction h (exp (t • (Complex.I • A))))
      (Complex.I • modelGen h A) 0 := by
  simp_rw [modelExp,modelGenScale]
  simpa only [zero_smul,exp_zero,Matrix.one_mul] using!
    (hasDerivAt_exp_smul_const (Complex.I • modelGen h A) (0 : ℝ))

theorem generatorFromPath (A : CMatrix (Fin d)) :
    (-Complex.I) • deriv (fun t : ℝ => modelAction h (exp (t • (Complex.I • A)))) 0 =
      modelGen h A := by
  calc
    _ = (-Complex.I) • (Complex.I • modelGen h A) :=
      congrArg (fun X : CMatrix (ModelIndex h) => (-Complex.I) • X) (unitaryGenerator h A).deriv
    _ = _ := by rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

end
end TrimmedKeyl487
