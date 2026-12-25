import Papers.TrimmedKeyl487.PureBorn

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem firstColumnContinuous : Continuous (firstColumn (d:=d)) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun U : Rotation d => U.val i 0)
  exact continuous_subtype_val.matrix_elem _ _

theorem firstColumnHaar (V : Rotation d) :
    (rotations d).map (fun U => V.val *ᵥ firstColumn U) = (rotations d).map firstColumn := by
  have hm : Measurable (fun U : Rotation d => V * U) := measurable_const_mul V
  have he : (fun U => V.val *ᵥ firstColumn U) = firstColumn ∘ (fun U : Rotation d => V * U) := rfl
  rw [he,← Measure.map_map firstColumnContinuous.measurable hm,map_mul_left_eq_self]

omit [NeZero d] in
theorem coordNorm (x : Fin d → ℂ) :
    star x ⬝ᵥ x = ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))‖:ℂ))^2 := by
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct (𝕜:=ℂ)
    (x:=WithLp.toLp 2 x) (y:=WithLp.toLp 2 x),inner_self_eq_norm_sq_to_K]
  rfl

theorem firstColumnUnit (U : Rotation d) :
    ‖(WithLp.toLp 2 (firstColumn U) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
  have he := firstColumnLength U
  rw [coordNorm,← Complex.ofReal_pow,Complex.ofReal_eq_one] at he
  have h := norm_nonneg (WithLp.toLp 2 (firstColumn U) : EuclideanSpace ℂ (Fin d))
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith)

end
end TrimmedKeyl487
