import Papers.TrimmedKeyl487.PowerGrid
import Papers.TrimmedKeyl487.SeparatePolynomial

open QIT Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix.Norms.Operator NNReal
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

theorem powerDetLine (A B : CMatrix (Fin m)) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ, powerDet (A + t • B) = p.eval (t : ℂ) := by
  let P : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)
  refine ⟨powerDet P,fun t => ?_⟩
  let φ := Polynomial.evalRingHom (t : ℂ)
  have he : φ.mapMatrix P = A + t • B := by
    ext i j
    simp [φ,P,RingHom.mapMatrix_apply,Complex.real_smul]
    exact mul_comm _ _
  exact ((powerDetMap φ P).trans (congrArg powerDet he)).symm

def hermDet (x : Fin m × Fin m → ℝ) :=
  powerDet (hermOf (toLp 2 x))

theorem hermDetMeasurable : Measurable (hermDet (m := m)) :=
  powerDetContinuous.measurable.comp
    (hermOf.continuous_of_finiteDimensional.measurable.comp (WithLp.measurable_toLp 2 _))

theorem hermDetSeparate (x : Fin m × Fin m → ℝ) (i : Fin m × Fin m) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ, hermDet (Function.update x i t) = p.eval (t : ℂ) := by
  let a : HermCoords m := toLp 2 (Function.update x i 0)
  let b : HermCoords m := toLp 2 (Function.update (fun _ => (0 : ℝ)) i 1)
  obtain ⟨p,hp⟩ := powerDetLine (hermOf a) (hermOf b)
  refine ⟨p,fun t => ?_⟩
  have he : toLp 2 (Function.update x i t) = a + t • b := by
    ext j
    by_cases h : j = i
    · subst j; simp [a,b]
    · simp [a,b,h]
  rw [hermDet,he,map_add,map_smul,hp]

theorem guePowerDet (hm : 0 < m) : ∀ᵐ A ∂gueLaw m, powerDet A ≠ 0 := by
  let u := ofLp (hermRead (distinctMatrix m))
  have hu : hermDet u ≠ 0 := by
    rw [hermDet,show toLp 2 u = hermRead (distinctMatrix m) from rfl,
      hermOfRead (distinctHermitian m)]
    exact distinctPowerDet m
  let μ := gaussianReal 0 (m : ℝ≥0)⁻¹
  let : NullSingletonClass μ :=
    nullSingletonClass_gaussianReal (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  have ha := separatePolynomialAE μ hermDet hermDetMeasurable hermDetSeparate u hu
  have he : (gueLaw m).map (fun A => ofLp (hermRead A)) =
      Measure.pi (fun _ : Fin m × Fin m => μ) := gueCoordLaw m
  rw [← he] at ha
  have hc : Measurable (fun A : CMatrix (Fin m) => ofLp (hermRead A)) :=
    Measurable.of_eval gueReadMeasurable
  filter_upwards [ae_of_ae_map hc.aemeasurable ha,gueHermitianAE m] with A h ha'
  simpa only [hermDet,toLp_ofLp,hermOfRead ha'] using h

theorem gueSimple (hm : 0 < m) :
    ∀ᵐ A ∂gueLaw m, ∃ ha : A.IsHermitian, Function.Injective ha.eigenvalues := by
  filter_upwards [guePowerDet hm,gueHermitianAE m] with A hn ha
  exact ⟨ha,(powerDetSimple ha).mp hn⟩

end
end TrimmedKeyl487
