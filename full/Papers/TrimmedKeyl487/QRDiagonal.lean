import Papers.TrimmedKeyl487.QRReconstruct

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

theorem qrInnerResidual (M : CMatrix (Fin d)) (i : Fin d) :
    inner ℂ (gramSchmidt ℂ (qrColumns M) i) (qrColumns M i) =
      (‖gramSchmidt ℂ (qrColumns M) i‖ : ℂ)^2 := by
  rw [gramSchmidt_def'' ℂ (qrColumns M) i,inner_add_right,inner_sum,
    inner_self_eq_norm_sq_to_K]
  have he (j : Fin d) (hj : j ∈ Finset.Iio i) :
      inner ℂ (gramSchmidt ℂ (qrColumns M) i) (gramSchmidt ℂ (qrColumns M) j) = 0 :=
    gramSchmidt_orthogonal ℂ _ (Finset.mem_Iio.mp hj).ne'
  rw [Finset.sum_eq_zero (fun j hj => by rw [inner_smul_right,he j hj,mul_zero]),add_zero]
  rfl

theorem qrDiagonal (ha : IsUnit A) (i : Fin d) :
    qrR A i i = (‖gramSchmidt ℂ (qrColumns A) i‖ : ℂ) := by
  have hn : (‖gramSchmidt ℂ (qrColumns A) i‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (qrResidualNe ha i))
  rw [qrEntry,gramSchmidtNormed,inner_smul_left,qrInnerResidual]
  change conj ((‖gramSchmidt ℂ (qrColumns A) i‖ : ℂ)⁻¹) * _ = _
  rw [map_inv₀,Complex.conj_ofReal,pow_two,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

end
end TrimmedKeyl487
