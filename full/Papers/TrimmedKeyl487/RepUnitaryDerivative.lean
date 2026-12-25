import Papers.TrimmedKeyl487.ModelPath
import Papers.TrimmedKeyl487.FlowBasis
import Papers.TrimmedKeyl487.Representation

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem hermitianExponential {B : CMatrix (Fin d)} (hb : B.IsHermitian) (s : ℝ) :
    exp (s • (Complex.I • B)) ∈ unitary (CMatrix (Fin d)) := by
  have h : star (Complex.I • B) = -(Complex.I • B) := by
    rw [star_smul,Complex.star_def,Complex.conj_I,show star B = B from hb.eq,neg_smul]
  exact (TKBounds.flagRotation _ h s).property

theorem repUnitaryDerivative (a : Diagram d n) (B : CMatrix (Fin d)) :
    HasDerivAt (fun s : ℝ => repAction a (exp (s • (Complex.I • B))))
      (Complex.I • repGenerator a B) 0 ∧
    (-Complex.I) • deriv (fun s : ℝ => repAction a (exp (s • (Complex.I • B)))) 0 =
      (directEmbedding a)ᴴ * copyGenerator B n * directEmbedding a := by
  have he : (directEmbedding a)ᴴ * copyGenerator B n * directEmbedding a =
      modelGen (heights a) B := modelGeneratorWires _ (diagramOrder a) B
  rw [repGenerator,he]
  exact ⟨unitaryGenerator _ _,generatorFromPath _ _⟩

theorem generatorRestriction (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (B : CMatrix (Fin d)) :
    copyGenerator B n * modelEmbedding h e = modelEmbedding h e * modelGen h B := by
  have he := generatorCompression (copyGenerator B n) (modelEmbedding h e) (modelIso h e)
    (fun s => ⟨modelAction h (exp (s • B)),by rw [expCopyGenerator];exact modelIntertwine _ _ _⟩)
  rw [modelGeneratorWires] at he
  exact he

end
end TrimmedKeyl487
