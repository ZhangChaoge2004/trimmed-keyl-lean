import Papers.TrimmedKeyl487.PlaneFrame
import Papers.TrimmedKeyl487.FiniteBornLaw

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b : ℕ} {P : CMatrix (Fin d)}

def reflectionMatrix (P : CMatrix (Fin d)) := P - (1-P)

theorem reflectionProps (hp : isPlane b P) :
    (reflectionMatrix P).IsHermitian ∧ reflectionMatrix P * reflectionMatrix P = 1 := by
  have hc := projectionComplement hp
  have he : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp.2.1,sub_self]
  have hf : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp.2.1,sub_self]
  rw [reflectionMatrix]
  exact ⟨hp.1.sub hc.1,by
    rw [Matrix.sub_mul,Matrix.mul_sub P P (1-P),Matrix.mul_sub (1-P) P (1-P),
      hp.2.1,hc.2.1,he,hf]; abel⟩

theorem reflectionRecover (P : CMatrix (Fin d)) :
    (1/2 : ℂ) • (1 + reflectionMatrix P) = P := by
  rw [reflectionMatrix,show 1 + (P - (1-P)) = P+P by abel,← two_smul ℂ P,
    smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

end
end TrimmedKeyl487
