import Papers.TrimmedKeyl487.ZeroPad

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m d : ℕ}

def clipScale (Y : CMatrix (Fin m)) := max (16 : ℝ) ‖Y‖

def clipQuery (Y : CMatrix (Fin m)) := (clipScale Y)⁻¹ • Y

theorem clipScalePositive (Y : CMatrix (Fin m)) : 0 < clipScale Y :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _)

theorem clipContinuous : Continuous (clipQuery (m := m)) :=
  ((continuous_const.max continuous_id.norm).inv₀
    (fun Y => (clipScalePositive Y).ne')).smul continuous_id

theorem clipHermitian {Y : CMatrix (Fin m)} (hy : Y.IsHermitian) : (clipQuery Y).IsHermitian := by
  rw [IsHermitian,clipQuery,conjTranspose_smul,hy.eq,star_trivial]

theorem clipNorm (Y : CMatrix (Fin m)) : ‖clipQuery Y‖ ≤ 1 := by
  rw [clipQuery,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (clipScalePositive Y),
    inv_mul_le_iff₀ (clipScalePositive Y),mul_one]
  exact le_max_right _ _

theorem traceSquareBound {A : CMatrix (Fin m)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    (A*A).trace.re ≤ m := by
  have hsq : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  have hb : ‖A*A‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul hn hn (norm_nonneg _) zero_le_one)
  rw [hsq.trace_eq_sum_eigenvalues,Complex.re_sum]
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change hsq.eigenvalues i ≤ 1
      let : NeZero m := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
      have he := spectrum.norm_le_norm_of_mem (hsq.eigenvalues_mem_spectrum_real i)
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ he).trans hb)
    _ = _ := by simp

theorem centeredSquare [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    let C := A - (A.trace / (d : ℂ)) • (1 : CMatrix (Fin d))
    (Cᴴ * C).trace.re = (A*A).trace.re - A.trace.re ^ 2 / d := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hs : star A.trace = A.trace := by rw [← trace_conjTranspose,ha.eq]
  have ht : (A.trace.re : ℂ) = A.trace := Complex.conj_eq_iff_re.mp hs
  let C := A - (A.trace / (d : ℂ)) • (1 : CMatrix (Fin d))
  have he : (Cᴴ * C).trace = (A*A).trace - ((A.trace.re ^ 2 / d : ℝ) : ℂ) := by
    unfold C
    rw [conjTranspose_sub,ha.eq,conjTranspose_smul,conjTranspose_one,star_div₀,hs,star_natCast,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      trace_sub,trace_sub,trace_smul,trace_smul,trace_sub,trace_smul,trace_one,Fintype.card_fin,
      Complex.ofReal_div,Complex.ofReal_pow,ht,Complex.ofReal_natCast]
    simp only [smul_eq_mul]
    field_simp
    ring
  exact congrArg Complex.re he

def plantedQuery (h : m ≤ d) (Y : CMatrix (Fin m)) := zeroPad h (clipQuery Y)

theorem plantedContinuous (h : m ≤ d) : Continuous (plantedQuery h) :=
  (zeroPadContinuous h).comp clipContinuous

theorem plantedRead (h : m ≤ d) (ρ Y : CMatrix (Fin m)) :
    (zeroPad h ρ * plantedQuery h Y).trace.re = (ρ * Y).trace.re / max 16 ‖Y‖ := by
  rw [plantedQuery,zeroPadMul,zeroPadTrace,clipQuery,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,clipScale,div_eq_inv_mul]

theorem plantedValid (h : m ≤ d) (hm : 0 < m) {Y : CMatrix (Fin m)} (hy : Y.IsHermitian) :
    let B := plantedQuery h Y
    let C := B - (B.trace / (d : ℂ)) • (1 : CMatrix (Fin d))
    B.IsHermitian ∧ ‖B‖ ≤ 1 ∧ (Cᴴ*C).trace.re ≤ (B*B).trace.re ∧ (B*B).trace.re ≤ m := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨(hm.trans_le h).ne'⟩
  have hb := zeroPadStar h (clipHermitian hy)
  refine ⟨hb,(zeroPadNorm h (clipQuery Y)).trans_le (clipNorm Y),?_,?_⟩
  · exact (centeredSquare hb).trans_le (sub_le_self _ (by positivity))
  · change (zeroPad h (clipQuery Y) * zeroPad h (clipQuery Y)).trace.re ≤ _
    rw [zeroPadMul,zeroPadTrace]
    exact traceSquareBound (clipHermitian hy) (clipNorm Y)

end
end TrimmedKeyl487
