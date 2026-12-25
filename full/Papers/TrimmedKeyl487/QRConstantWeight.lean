import Papers.TrimmedKeyl487.QRRealParts

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem qrConstantWeight (hb : B.IsHermitian) :
    keylMoment h (TKBounds.sectorRead h B) = modelGen h B := by
  have hg : qrRealRegular (d:=d) (fun _ => 1) := fun _ =>
    ⟨Set.univ,Filter.univ_mem,fun _ => 1,contDiffOn_const,fun _ _ => rfl⟩
  have he := qrRealParts h hb hg (fun _ _ => rfl)
  simp only [keylNormalized,Matrix.one_mul,mul_one,deriv_const',sub_zero] at he
  ext i j
  have hx := congrArg (fun M => M i j) he
  simp only [Matrix.add_apply,keylMoment,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc,integral_const_mul] at hx
  change (∫ U, (TKBounds.sectorRead h B U : ℂ) * keylDensity h U i j ∂flagHaar d) = _
  linear_combination -hx / 2

end
end TrimmedKeyl487
