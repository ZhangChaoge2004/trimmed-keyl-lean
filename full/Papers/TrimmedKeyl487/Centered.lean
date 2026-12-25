import Papers.TrimmedKeyl487.UpperAssembly

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def centered (A : CMatrix (Fin d)) := A - (A.trace / (d : ℂ)) • (1 : CMatrix (Fin d))
def halfQuery (A : CMatrix (Fin d)) := (2 : ℂ)⁻¹ • centered A

theorem centerStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) : (centered A).IsHermitian := by
  have hs : star A.trace = A.trace := by rw [← trace_conjTranspose,ha.eq]
  rw [IsHermitian,centered,conjTranspose_sub,ha.eq,conjTranspose_smul,conjTranspose_one,
    star_div₀,hs,star_natCast]

theorem halfStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) : (halfQuery A).IsHermitian := by
  rw [IsHermitian,halfQuery,conjTranspose_smul,(centerStar ha).eq]
  simp

theorem halfTrace [NeZero d] (A : CMatrix (Fin d)) : (halfQuery A).trace = 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [halfQuery,trace_smul,centered,trace_sub,trace_smul,smul_eq_mul,smul_eq_mul,trace_one,Fintype.card_fin,
    div_mul_cancel₀ _ hd,sub_self,mul_zero]

theorem scalarPartBound [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    ‖A.trace / (d : ℂ)‖ ≤ 1 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hd,one_mul,ha.trace_eq_sum_eigenvalues]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      change ‖((ha.eigenvalues i : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]
      exact (spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)).trans hn
    _ = _ := by simp

theorem halfBound [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    ‖halfQuery A‖ ≤ 1 := by
  rw [halfQuery,norm_smul,norm_inv,show ‖(2 : ℂ)‖ = 2 by norm_num,centered]
  have he := norm_sub_le A ((A.trace / (d : ℂ)) • (1 : CMatrix (Fin d)))
  rw [norm_smul,norm_one,mul_one] at he
  linarith [scalarPartBound ha hn]

theorem halfFrobenius {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    (halfQuery A * halfQuery A).trace.re = ((centered A)ᴴ * centered A).trace.re / 4 := by
  rw [halfQuery,(centerStar ha).eq,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul]
  generalize (centered A * centered A).trace = z
  simp [Complex.mul_re,Complex.inv_re,Complex.inv_im]
  ring

theorem halfRead (R A : CMatrix (Fin d)) (hr : R.trace = 1) :
    (R * halfQuery A).trace = (2 : ℂ)⁻¹ * ((R*A).trace - A.trace / d) := by
  rw [halfQuery,Matrix.mul_smul,trace_smul,smul_eq_mul,centered,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,trace_sub,trace_smul,hr,smul_eq_mul,mul_one]

theorem halfError [NeZero d] {ρ : CMatrix (Fin d)} (ht : ρ.trace = 1) (hn : 0 < n)
    (A : CMatrix (Fin d)) (z : Outcome d n) :
    TKBounds.queryError decoder ρ (halfQuery A) z = TKBounds.queryError decoder ρ A z / 2 := by
  rw [TKBounds.queryError,TKBounds.queryError,
    halfRead _ _ (decoderProperties hn (Nat.pos_of_ne_zero (NeZero.ne _)) z).2,halfRead _ _ ht]
  simp [Complex.mul_re,Complex.inv_re,Complex.inv_im]
  ring

end
end TrimmedKeyl487
