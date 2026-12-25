import Papers.TrimmedKeyl487.SquareBlocks

open QIT Matrix MeasureTheory Filter
open scoped Kronecker ComplexOrder Matrix.Norms.Operator Topology
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n b : ℕ} (a : Diagram d n)

theorem squareOffDiagonal (X : CMatrix (Fin d)) {s t : SquareCopies a} (hne : s ≠ t) :
    (squareBlock a s)ᴴ * squareAction a X * squareBlock a t = 0 := by
  rw [Matrix.mul_assoc,squareIntertwine,← Matrix.mul_assoc,squareBlockOrthogonal a hne,
    Matrix.zero_mul]

theorem squareAverageOff [NeZero d] (h : b ≤ d) {s t : SquareCopies a} (hne : s ≠ t) :
    (∫ U, (squareBlock a s)ᴴ * squareAction a (randomProjector h U) * squareBlock a t
      ∂rotations d) = 0 := by
  simp_rw [fun U => squareOffDiagonal a (randomProjector h U) hne]
  exact integral_zero _ _

def regularPlane (P : CMatrix (Fin d)) (t : ℂ) := P + t • (1-P)

theorem regularPlaneInverse (P : CMatrix (Fin d)) (hp : P * P = P) {t : ℂ} (ht : t ≠ 0) :
    regularPlane P t * regularPlane P t⁻¹ = 1 := by
  have h₁ : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h₂ : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  have h₃ : (1-P) * (1-P) = 1-P := by rw [Matrix.mul_sub,Matrix.mul_one,h₂,sub_zero]
  rw [regularPlane,regularPlane,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,hp,h₁,h₂,h₃,smul_zero,smul_zero,
    smul_smul,mul_inv_cancel₀ ht,one_smul,add_zero,zero_add,add_sub_cancel]

theorem regularPlaneUnit (P : CMatrix (Fin d)) (hp : P * P = P) {t : ℂ} (ht : t ≠ 0) :
    IsUnit (regularPlane P t) :=
  IsUnit.of_mul_eq_one (regularPlane P t⁻¹) (regularPlaneInverse P hp ht)

theorem regularPlaneLimit (P : CMatrix (Fin d)) :
    Tendsto (regularPlane P) (𝓝[≠] (0 : ℂ)) (𝓝 P) := by
  have hc : Continuous (regularPlane P) := continuous_const.add (continuous_id.smul continuous_const)
  simpa only [regularPlane,zero_smul,add_zero] using
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))

theorem squareActionContinuous : Continuous (squareAction a) := by
  apply continuous_matrix
  intro i j
  have he (i j : RepIndex a) : Continuous (fun X : CMatrix (Fin d) => repAction a X i j) :=
    (continuous_apply_apply i j).comp (repContinuous a)
  exact (he _ _).mul (he _ _)

theorem squareSingularLimit (P : CMatrix (Fin d)) :
    Tendsto (fun t => squareAction a (regularPlane P t)) (𝓝[≠] (0 : ℂ))
      (𝓝 (∑ s : SquareCopies a, squareBlock a s * repAction s.1 P * (squareBlock a s)ᴴ)) := by
  rw [← squareDecomposition]
  exact ((squareActionContinuous a).tendsto P).comp (regularPlaneLimit P)

theorem squarePlaneLimit (h : b ≤ d) (U : Rotation d) :
    (∀ t : ℂ, t ≠ 0 → IsUnit (regularPlane (randomProjector h U) t)) ∧
    Tendsto (fun t => squareAction a (regularPlane (randomProjector h U) t)) (𝓝[≠] (0 : ℂ))
      (𝓝 (∑ s : SquareCopies a, squareBlock a s *
        repAction s.1 (randomProjector h U) * (squareBlock a s)ᴴ)) := by
  refine ⟨fun _ ht => regularPlaneUnit _ ?_ ht,squareSingularLimit a _⟩
  rw [randomProjector,Matrix.mul_assoc,← Matrix.mul_assoc (randomFrame h U)ᴴ,
    randomFrameIso,Matrix.one_mul]

end
end TrimmedKeyl487
