import Papers.TrimmedKeyl487.StrictDecoder

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def liftProjector (V : ReferenceIsometry I J) (P : CMatrix I) : CMatrix J :=
  V.matrix * P * V.matrixᴴ

theorem liftProjectorFacts (V : ReferenceIsometry I J) {P : CMatrix I}
    (hs : Pᴴ = P) (hi : P * P = P) :
    (liftProjector V P)ᴴ = liftProjector V P ∧
    liftProjector V P * liftProjector V P = liftProjector V P ∧
    (liftProjector V P).trace = P.trace := by
  unfold liftProjector
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hs,Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.matrixᴴ,V.isometry,Matrix.one_mul,← Matrix.mul_assoc P,hi]
  · rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,V.isometry,Matrix.one_mul]

theorem tensorLiftAmp (V : ReferenceIsometry I J) (v : PureVector I) (u : PureVector J)
    (hv : V.matrix *ᵥ v.amp = u.amp) (n : ℕ) :
    (V.tensorPower n).matrix *ᵥ (v.tensorPower n).amp = (u.tensorPower n).amp := by
  induction n with
  | zero =>
    funext j
    cases j
    change (∑ _ : TensorPower I 0, (1:ℂ) * 1) = 1
    simp [QIT.tensorPower_card]
  | succ n ih =>
    funext ⟨i,j⟩
    change (∑ z : I × TensorPower I n,
      (V.matrix i z.1 * (V.tensorPower n).matrix j z.2) *
        (v.amp z.1 * (v.tensorPower n).amp z.2)) = u.amp i * (u.tensorPower n).amp j
    rw [← hv,← ih,Fintype.sum_prod_type]
    simp only [mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem liftRestNorm (V : ReferenceIsometry I J) (P : CMatrix I) (v : I → ℂ) :
    ‖WithLp.toLp 2 ((1-liftProjector V P) *ᵥ (V.matrix *ᵥ v))‖^2 =
    ‖WithLp.toLp 2 ((1-P) *ᵥ v)‖^2 := by
  have he : (1-liftProjector V P) * V.matrix = V.matrix * (1-P) := by
    rw [liftProjector,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (V.matrix * P),
      V.isometry,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one]
  rw [mulVec_mulVec,he,← mulVec_mulVec,← rankOneMatrix_trace_re_eq_norm_sq,
    ← rankOneMatrix_trace_re_eq_norm_sq,rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
    trace_mul_comm,← Matrix.mul_assoc,V.isometry,Matrix.one_mul]

theorem compressedProjectTrace {H : ℕ} (V : ReferenceIsometry I J) (P : CMatrix I)
    (E : POVM (Fin H) J) (i : Fin H) :
    ((E.compressByIsometry V.matrix V.isometry).effects i * P).trace =
    (E.effects i * liftProjector V P).trace := by
  change (V.matrixᴴ * E.effects i * V.matrix * P).trace = _
  rw [liftProjector,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm V.matrixᴴ,Matrix.mul_assoc]

end
end TrimmedKeyl487
