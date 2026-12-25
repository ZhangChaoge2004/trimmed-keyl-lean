import Papers.TrimmedKeyl487.HermRotation
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open QIT Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix.Norms.Operator RealInnerProductSpace NNReal
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def gueScale (m : ℕ) : ℝ := (Real.sqrt (m : ℝ))⁻¹

def gueMatrix (x : HermCoords m) : CMatrix (Fin m) := gueScale m • hermOf x

def gueLaw (m : ℕ) : Measure (CMatrix (Fin m)) :=
  (stdGaussian (HermCoords m)).map gueMatrix

theorem gueScaleSq (m : ℕ) : gueScale m ^ 2 = (m : ℝ)⁻¹ := by
  rw [gueScale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem gueStar (x : HermCoords m) : (gueMatrix x).IsHermitian := by
  rw [IsHermitian,gueMatrix,conjTranspose_smul,star_trivial,(hermOfStar x).eq]

theorem gueContinuous : Continuous (gueMatrix (m := m)) :=
  (hermOf (m := m)).continuous_of_finiteDimensional.const_smul (gueScale m)

instance gueProbability (m : ℕ) : IsProbabilityMeasure (gueLaw m) :=
  ⟨by rw [gueLaw,Measure.map_apply gueContinuous.measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem gueHermitianAE (m : ℕ) : ∀ᵐ A ∂gueLaw m, A.IsHermitian := by
  have he : MeasurableSet {A : CMatrix (Fin m) | A.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  apply (ae_map_iff gueContinuous.measurable.aemeasurable he).mpr
  exact Filter.Eventually.of_forall gueStar

theorem gueRotated (U : Rotation m) (x : HermCoords m) :
    gueMatrix (hermRotation U x) = U.val * gueMatrix x * U.valᴴ := by
  rw [gueMatrix,hermRotated,gueMatrix,Matrix.mul_smul,Matrix.smul_mul]

theorem gueInvariant (U : Rotation m) :
    (gueLaw m).map (fun A => U.val * A * U.valᴴ) = gueLaw m := by
  have hc : Continuous (fun A => U.val * A * U.valᴴ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [gueLaw,Measure.map_map hc.measurable gueContinuous.measurable]
  have he : (fun A => U.val * A * U.valᴴ) ∘ gueMatrix = gueMatrix ∘ hermRotation U :=
    funext fun x => (gueRotated U x).symm
  rw [he,← Measure.map_map gueContinuous.measurable (hermRotation U).continuous.measurable,
    stdGaussian_map]

theorem gueCoordinates (x : HermCoords m) : hermRead (gueMatrix x) = gueScale m • x := by
  change hermProjection (gueScale m • hermOf x) = _
  rw [map_smul,show hermProjection (hermOf x) = x from hermReadOf x]

theorem gueCoordLaw (m : ℕ) :
    (gueLaw m).map (fun A => ofLp (hermRead A)) =
      Measure.pi (fun _ : Fin m × Fin m => gaussianReal 0 (m : ℝ≥0)⁻¹) := by
  have hc : Measurable (fun A : CMatrix (Fin m) => ofLp (hermRead A)) :=
    (WithLp.measurable_ofLp 2 _).comp hermProjection.continuous_of_finiteDimensional.measurable
  rw [gueLaw,Measure.map_map hc gueContinuous.measurable,← map_pi_eq_stdGaussian,
    Measure.map_map (hc.comp gueContinuous.measurable) (WithLp.measurable_toLp 2 _)]
  let f := fun _ : Fin m × Fin m => fun x : ℝ => gueScale m * x
  have he : ((fun A => ofLp (hermRead A)) ∘ gueMatrix) ∘ (toLp 2) =
      (fun x : Fin m × Fin m → ℝ => fun i => f i (x i)) := by
    ext x i
    simp only [Function.comp_apply,gueCoordinates,PiLp.smul_apply,smul_eq_mul,f]
  rw [he,Measure.pi_map_pi (f := f) (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
  have hs : NNReal.mk (gueScale m ^ 2) (sq_nonneg _) = (m : ℝ≥0)⁻¹ := by
    ext
    simp [gueScaleSq]
  simp only [f,gaussianReal_map_const_mul,mul_zero,mul_one,hs]

theorem gueFunctional (A : CMatrix (Fin m)) (ha : A.IsHermitian) (x : HermCoords m) :
    (A * gueMatrix x).trace.re = gueScale m * ⟪hermRead A,x⟫ := by
  rw [gueMatrix,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    ← hermPair,hermOfRead ha]

theorem gueFunctionalLaw (A : CMatrix (Fin m)) (ha : A.IsHermitian) :
    (gueLaw m).map (fun X => (A*X).trace.re) =
      gaussianReal 0 ((A*A).trace.re / m).toNNReal := by
  let L := InnerProductSpace.toDual ℝ (HermCoords m) (gueScale m • hermRead A)
  have he : (fun X => (A*X).trace.re) ∘ gueMatrix = ⇑L := by
    ext x
    rw [Function.comp_apply,gueFunctional _ ha]
    exact (real_inner_smul_left _ _ _).symm
  have hc : Continuous (fun X => (A*X).trace.re) :=
    Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace
  rw [gueLaw,Measure.map_map hc.measurable gueContinuous.measurable,he,
    IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
  have hn : ‖L‖^2 = (A*A).trace.re / m := by
    rw [show ‖L‖ = ‖gueScale m • hermRead A‖ from (InnerProductSpace.toDual ℝ _).norm_map _,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,gueScaleSq,← hermSquare,hermOfRead ha,div_eq_inv_mul]
  rw [hn]

end
end TrimmedKeyl487
