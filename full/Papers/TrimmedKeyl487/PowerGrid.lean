import Papers.TrimmedKeyl487.GUEBlend
import Mathlib.LinearAlgebra.Vandermonde

open QIT Matrix Unitary
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def powerGrid {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin m) R) :=
  Matrix.of (fun i j : Fin m => (A^(i.val+j.val)).trace)

def powerDet {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin m) R) := (powerGrid A).det

theorem powerDetMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin m) (Fin m) R) : φ (powerDet A) = powerDet (φ.mapMatrix A) := by
  have he : φ.mapMatrix (powerGrid A) = powerGrid (φ.mapMatrix A) := by
    apply Matrix.ext
    intro i j
    change φ ((A^(i.val+j.val)).trace) = ((φ.mapMatrix A)^(i.val+j.val)).trace
    rw [← map_pow,AddMonoidHom.map_trace]
    rfl
  rw [powerDet,RingHom.map_det,he]
  rfl

theorem powerDetContinuous : Continuous (powerDet (R := ℂ) (m := m)) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_id.pow (i.val + j.val)).matrix_trace

theorem powerDetOfSums (A : CMatrix (Fin m)) (v : Fin m → ℂ)
    (h : ∀ k : ℕ, (A^k).trace = ∑ i, v i ^ k) :
    powerDet A = (vandermonde v).det ^ 2 := by
  have he : powerGrid A = (vandermonde v)ᵀ * vandermonde v := by
    apply Matrix.ext
    intro i j
    rw [powerGrid,Matrix.of_apply,vandermonde_transpose_mul_vandermonde,h]
  rw [powerDet,he,det_mul,det_transpose,sq]

theorem tracePowHerm {A : CMatrix (Fin m)} (ha : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, (ha.eigenvalues i : ℂ)^k := by
  conv_lhs => rw [ha.spectral_theorem,← map_pow,conjStarAlgAut_apply,trace_mul_cycle,
    coe_star_mul_self,Matrix.one_mul,diagonal_pow,trace_diagonal]
  rfl

theorem powerDetSimple {A : CMatrix (Fin m)} (ha : A.IsHermitian) :
    powerDet A ≠ 0 ↔ Function.Injective ha.eigenvalues := by
  rw [powerDetOfSums A (fun i => (ha.eigenvalues i : ℂ)) (tracePowHerm ha),
    sq,mul_ne_zero_iff,and_self,det_vandermonde_ne_zero_iff]
  simp only [Function.Injective,Complex.ofReal_inj]

def distinctMatrix (m : ℕ) : CMatrix (Fin m) := diagonal (fun i => (i.val : ℂ))

theorem distinctHermitian (m : ℕ) : (distinctMatrix m).IsHermitian := by
  rw [IsHermitian,distinctMatrix]
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem distinctPowerDet (m : ℕ) : powerDet (distinctMatrix m) ≠ 0 := by
  have he (k : ℕ) : ((distinctMatrix m)^k).trace = ∑ i : Fin m, (i.val : ℂ)^k := by
    rw [distinctMatrix,diagonal_pow,trace_diagonal]
    rfl
  rw [powerDetOfSums _ _ he,sq,mul_ne_zero_iff,and_self,det_vandermonde_ne_zero_iff]
  intro i j hij
  exact Fin.ext (Nat.cast_injective (R := ℂ) hij)

end
end TrimmedKeyl487
