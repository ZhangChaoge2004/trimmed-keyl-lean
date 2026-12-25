import Papers.TrimmedKeyl487.OrderedSpectrum

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m f : ℕ}

def isPlane (f : ℕ) (P : CMatrix (Fin m)) :=
  P.IsHermitian ∧ P * P = P ∧ P.trace.re = f

theorem isoPlane {K : Matrix (Fin m) (Fin f) ℂ} (hk : Kᴴ * K = 1) :
    isPlane f (K * Kᴴ) := by
  refine ⟨?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,hk,Matrix.one_mul]
  · rw [trace_mul_comm,hk,trace_one,Fintype.card_fin,Complex.natCast_re]

theorem randomPlane (h : f ≤ m) (U : Rotation m) : isPlane f (randomProjector h U) :=
  isoPlane (randomFrameIso h U)

theorem planeChange {P : CMatrix (Fin m)} (hp : isPlane f P) (U : Rotation m) :
    isPlane f (U.valᴴ * P * U.val) := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  refine ⟨?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.1.eq,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (U.valᴴ * P),← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,
      hu,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U.valᴴ,hp.2.1]
  · rw [trace_mul_cycle,hu,Matrix.one_mul,hp.2.2]

theorem planeEntries {P : CMatrix (Fin m)} (hp : isPlane f P) (i : Fin m) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have ha := Matrix.posSemidef_conjTranspose_mul_self P
  rw [hp.1.eq,hp.2.1] at ha
  have hb := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hp.1.eq,
    show (1-P)*(1-P) = 1-P from (show IsIdempotentElem P from hp.2.1).one_sub] at hb
  have hh := (Complex.nonneg_iff.mp (hb.diag_nonneg (i := i))).1
  rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at hh
  exact ⟨(Complex.nonneg_iff.mp (ha.diag_nonneg (i := i))).1,sub_nonneg.mp hh⟩

theorem planeSum {P : CMatrix (Fin m)} (hp : isPlane f P) :
    ∑ i, (P i i).re = f := by
  rw [← hp.2.2,Matrix.trace,Complex.re_sum]
  rfl

theorem planeEqOfPair {P Q : CMatrix (Fin m)} (hp : isPlane f P) (hq : isPlane f Q)
    (he : (P*Q).trace.re = f) : P = Q := by
  have hm := Matrix.posSemidef_conjTranspose_mul_self (P-Q)
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  apply hm.trace_eq_zero_iff.mp
  refine Complex.ext ?_ (Complex.nonneg_iff.mp hm.trace_nonneg).2.symm
  rw [conjTranspose_sub,hp.1.eq,hq.1.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    hp.2.1,hq.2.1,trace_sub,trace_sub,trace_sub,trace_mul_comm Q P]
  simp only [Complex.sub_re,hp.2.2,hq.2.2,he,sub_self,Complex.zero_re]

theorem rotatedRead (U : Rotation m) (P : CMatrix (Fin m)) (v : Fin m → ℝ) :
    (P * unitaryDiag U v).trace.re = ∑ i, ((U.valᴴ * P * U.val) i i).re * v i := by
  rw [unitaryDiag,← Matrix.mul_assoc P _ U.valᴴ,trace_mul_comm _ U.valᴴ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem ownRead (h : f ≤ m) (U : Rotation m) (v : Fin m → ℝ) :
    (randomProjector h U * unitaryDiag U v).trace.re = ∑ i, firstRows f i * v i := by
  rw [rotatedRead,randomProjectorDiag,unitaryDiag]
  simp only [← Matrix.mul_assoc,rotationIso,Matrix.one_mul]
  rw [Matrix.mul_assoc,rotationIso,Matrix.mul_one]
  simp

end
end TrimmedKeyl487
