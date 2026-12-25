import Papers.TrimmedKeyl487.RepUnitaryDerivative

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem splitUnitaryDerivative {m : ℕ} (u : Fin k → Fin (d+1)) (v : Fin m → Fin (d+1))
    (B : CMatrix (Fin d)) :
    HasDerivAt (fun s : ℝ =>
        modelAction u (exp (s • (Complex.I • B))) ⊗ₖ modelAction v (exp (s • (Complex.I • B))))
      (Complex.I • splitSum (modelGen u B) (modelGen v B)) 0 := by
  let D := Complex.I • splitSum (modelGen u B) (modelGen v B)
  have he (s : ℝ) :
      modelAction u (exp (s • (Complex.I • B))) ⊗ₖ modelAction v (exp (s • (Complex.I • B))) =
        exp (s • D) := by
    unfold D splitSum
    rw [modelExp,modelExp,modelGenScale,modelGenScale,smul_add,← smul_kronecker,
      ← kronecker_smul,smul_add,← smul_kronecker,← kronecker_smul,expWireSum]
  simp_rw [he]
  simpa only [zero_smul,exp_zero,Matrix.one_mul] using! hasDerivAt_exp_smul_const D (0 : ℝ)

theorem derivativeIntertwine {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : Matrix ι κ ℂ) {f : ℝ → CMatrix ι} {g : ℝ → CMatrix κ} {A : CMatrix ι} {B : CMatrix κ}
    (hf : HasDerivAt f (Complex.I • A) 0) (hg : HasDerivAt g (Complex.I • B) 0)
    (h : ∀ s, f s * V = V * g s) : A * V = V * B := by
  let R := (mulRightLinearMap ι ℝ V).toContinuousLinearMap
  let L := (mulLeftLinearMap κ ℝ V).toContinuousLinearMap
  have ha : HasDerivAt (fun s => f s * V) ((Complex.I • A) * V) 0 :=
    R.hasFDerivAt.comp_hasDerivAt 0 hf
  have hb : HasDerivAt (fun s => V * g s) (V * (Complex.I • B)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hg
  simp_rw [h] at ha
  have he := ha.unique hb
  rw [Matrix.smul_mul,Matrix.mul_smul] at he
  exact (smul_right_injective _ Complex.I_ne_zero) he

end
end TrimmedKeyl487
