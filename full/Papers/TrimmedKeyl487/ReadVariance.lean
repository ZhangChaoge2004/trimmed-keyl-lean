import Papers.TrimmedKeyl487.PlantedRead

open QIT Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m f r : ℕ}

theorem traceVariance {ρ X : CMatrix (Fin m)} (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hx : X.IsHermitian) :
    (ρ * X).trace.re ^ 2 ≤ (ρ * (X * X)).trace.re := by
  let a := (ρ * X).trace.re
  have ha := posSemidef_conjTranspose_mul_self (X - a • (1 : CMatrix (Fin m)))
  rw [conjTranspose_sub,hx.eq,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul] at ha
  have he := (Complex.nonneg_iff.mp (positivePair hp ha)).1
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,ht,
    Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.one_re,a] at he
  nlinarith

theorem planePositiveMatrix {P : CMatrix (Fin m)} (hp : isPlane r P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rw [hp.1.eq,hp.2.1] at h
  exact h

theorem projectedSquare {P X : CMatrix (Fin m)} (hp : isPlane r P) (hx : X.IsHermitian) :
    0 ≤ (P * (X * X)).trace.re ∧ (P * (X * X)).trace.re ≤ (X*X).trace.re := by
  have h := posSemidef_conjTranspose_mul_self X
  rw [hx.eq] at h
  refine ⟨(Complex.nonneg_iff.mp (positivePair (planePositiveMatrix hp) h)).1,?_⟩
  have hc := posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hp.1.eq,
    show (1-P)*(1-P) = 1-P from (show IsIdempotentElem P from hp.2.1).one_sub] at hc
  have he := (Complex.nonneg_iff.mp (positivePair hc h)).1
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

variable [NeZero m] (k : r ≤ f) (t : f < m)

def signal (p : CMatrix (Fin m) × Rotation f) := stateRead k t p p.1

def squareRead (p : CMatrix (Fin m) × Rotation f) := stateRead k t p (p.1 * p.1)

theorem signalMeasurable : Measurable (signal k t) :=
  measurableStateRead k t measurable_fst

theorem squareReadMeasurable : Measurable (squareRead k t) :=
  measurableStateRead k t (measurableCProduct measurable_fst measurable_fst)

theorem readBounds (hr : 0 < r) (p : CMatrix (Fin m) × Rotation f) (hx : p.1.IsHermitian) :
    signal k t p ^ 2 ≤ squareRead k t p ∧
      squareRead k t p ≤ (p.1 * p.1).trace.re / r := by
  obtain ⟨hp,ht,_⟩ := plantedStateProperties k t hr p
  refine ⟨traceVariance hp ht hx,?_⟩
  rw [squareRead,stateRead,plantedState,Matrix.smul_mul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (projectedSquare (plantedIsPlane t k p.1 p.2) hx).2
    (by positivity)

end
end TrimmedKeyl487
