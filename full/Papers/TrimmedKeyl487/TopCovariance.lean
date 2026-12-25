import Papers.TrimmedKeyl487.MeasurableTop

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {m f : ℕ} (U : Rotation m)

def rotateBody (A : CMatrix (Fin m)) := U.val * A * U.valᴴ

theorem rotateBodyContinuous : Continuous (rotateBody U) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem rotatePlane {P : CMatrix (Fin m)} (hp : isPlane f P) : isPlane f (rotateBody U P) := by
  have he := planeChange hp U⁻¹
  change isPlane f ((U.valᴴ)ᴴ * P * U.valᴴ) at he
  rw [conjTranspose_conjTranspose] at he
  exact he

theorem rotateProduct (P X : CMatrix (Fin m)) :
    (P * rotateBody U X).trace = (U.valᴴ * P * U.val * X).trace := by
  rw [rotateBody,← Matrix.mul_assoc P _ U.valᴴ,trace_mul_comm _ U.valᴴ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem rotatePair (P X : CMatrix (Fin m)) :
    (rotateBody U P * rotateBody U X).trace = (P * X).trace := by
  rw [rotateProduct,rotateBody,← Matrix.mul_assoc U.valᴴ,← Matrix.mul_assoc U.valᴴ,
    rotationIso,Matrix.one_mul,Matrix.mul_assoc P,rotationIso,Matrix.mul_one]

theorem rotateMaximum {P X : CMatrix (Fin m)} (hp : maximizesPlane f X P) :
    maximizesPlane f (rotateBody U X) (rotateBody U P) := by
  refine ⟨rotatePlane U hp.1,fun Q hq => ?_⟩
  rw [rotatePair,rotateProduct]
  exact hp.2 _ (planeChange hq U)

theorem rotateProjector (h : f ≤ m) (V : Rotation m) :
    rotateBody U (randomProjector h V) = randomProjector h (U*V) := by
  unfold rotateBody randomProjector randomFrame
  rw [show (U*V).val = U.val * V.val by rfl,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable (h : f < m)

theorem rotateTop {X : CMatrix (Fin m)} (hx : X ∈ simpleHerm m)
    (hu : rotateBody U X ∈ simpleHerm m) :
    topPlane h (rotateBody U X) = rotateBody U (topPlane h X) :=
  maximizerUnique h hu.1 hu.2 (topMax h hu) (rotateMaximum U (topMax h hx))

theorem rotateTopAE : ∀ᵐ X ∂gueLaw m, topPlane h (rotateBody U X) = rotateBody U (topPlane h X) := by
  have ht := simpleFull (Nat.zero_lt_of_lt h)
  have hm : ∀ᵐ X ∂(gueLaw m).map (rotateBody U), X ∈ simpleHerm m := by
    rw [show (gueLaw m).map (rotateBody U) = gueLaw m from gueInvariant U]
    exact ht
  filter_upwards [ht,ae_of_ae_map (rotateBodyContinuous U).measurable.aemeasurable hm] with X hx hu
  exact rotateTop U h hx hu

theorem topInvariant :
    (gueLaw m).map (fun X => rotateBody U (topPlane h X)) = (gueLaw m).map (topPlane h) := by
  have he : (fun X => rotateBody U (topPlane h X)) =ᵐ[gueLaw m] topPlane h ∘ rotateBody U :=
    (rotateTopAE U h).mono fun _ hh => hh.symm
  rw [Measure.map_congr he,← Measure.map_map (topMeasurable h) (rotateBodyContinuous U).measurable,
    show (gueLaw m).map (rotateBody U) = gueLaw m from gueInvariant U]

end
end TrimmedKeyl487
