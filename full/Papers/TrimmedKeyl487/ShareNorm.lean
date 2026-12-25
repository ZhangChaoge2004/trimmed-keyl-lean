import Papers.TrimmedKeyl487.HaarColumn

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

omit [NeZero b] in
theorem shareNorm {P : CMatrix (Fin d)} (hp : isPlane b P) (U : Rotation d) :
    flagShare P U =
      ‖(WithLp.toLp 2 (P *ᵥ firstColumn U) : EuclideanSpace ℂ (Fin d))‖^2 := by
  have he := coordNorm (P *ᵥ firstColumn U)
  rw [star_mulVec,← dotProduct_mulVec,hp.1.eq,mulVec_mulVec,hp.2.1,← Complex.ofReal_pow] at he
  rw [flagShare,firstOuter,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,he,Complex.ofReal_re]

end
end TrimmedKeyl487
