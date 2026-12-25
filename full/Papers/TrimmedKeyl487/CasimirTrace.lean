import Papers.TrimmedKeyl487.LeadingExchange

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

theorem headExchangeTrace (d n : ℕ) : (headExchange d n).trace = (n : ℂ) * (d : ℂ)^n := by
  rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
  have he (w : Word d n) : (∑ i : Fin d, (headExchange d n).diag (i,w)) = (n : ℂ) := by
    change (∑ i : Fin d, genUnit n i i w w) = _
    simp only [genDiagonal,diagonal_apply_eq,← Nat.cast_sum,weightSum]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,QIT.tensorPower_card,Fintype.card_fin,
    Nat.cast_pow,mul_comm]

theorem casimirTraceStep (d n : ℕ) :
    (casimirOp d (n+1)).trace =
      (d : ℂ) * d^(n+1) + d * (casimirOp d n).trace + 2 * ((n : ℂ) * d^n) := by
  rw [casimirStep]
  change Matrix.trace ((d : ℂ) • (1 : CMatrix (Fin d × Word d n)) +
    (1 : CMatrix (Fin d)) ⊗ₖ casimirOp d n + (2 : ℂ) • headExchange d n) = _
  rw [trace_add,trace_add,trace_smul,trace_kronecker,trace_smul,smul_eq_mul,smul_eq_mul,
    headExchangeTrace,trace_one,trace_one,Fintype.card_prod,QIT.tensorPower_card,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,pow_succ']

theorem casimirTrace (d n : ℕ) :
    (d : ℂ) * (casimirOp d n).trace =
      (d : ℂ)^n * ((n : ℂ)*d*d + n*((n : ℂ)-1)) := by
  induction n with
  | zero =>
    have he : casimirOp d 0 = 0 := by simp [casimirOp,genUnit,copyGenerator]
    simp [he]
  | succ n ih =>
    rw [casimirTraceStep,Nat.cast_succ,pow_succ]
    linear_combination (norm := ring) (d : ℂ) * ih

theorem normalizedCasimirTrace (hd : 0 < d) (n : ℕ) :
    (casimirOp d n).trace / (d : ℂ)^n = (n : ℂ)*d + n*((n : ℂ)-1)/d := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [div_eq_iff (pow_ne_zero n h)]
  apply mul_left_cancel₀ h
  rw [casimirTrace]
  field_simp

theorem casimirBlockTrace (a : Diagram d n) (j : Fin (multiplicity a)) :
    (casimirOp d n * (seedEmbedding a j * (seedEmbedding a j)ᴴ)).trace =
      (casimirPairs (rows a) : ℂ) * (sectorDim a d : ℂ) := by
  rw [← Matrix.mul_assoc,casimirIrrep,Matrix.smul_mul,trace_smul,smul_eq_mul,
    trace_mul_comm,seedEmbeddingIso,trace_one,sectorDimFull]

theorem casimirLabelSum (d n : ℕ) :
    ∑ a : Diagram d n, (casimirPairs (rows a) : ℂ) * (multiplicity a : ℂ) *
      (sectorDim a d : ℂ) = (casimirOp d n).trace := by
  have he := congrArg (fun Q => (casimirOp d n * Q).trace) (resolutionOne d n)
  rw [resolution,Fintype.sum_sigma,Matrix.mul_one] at he
  simp only [Matrix.mul_sum,trace_sum,casimirBlockTrace,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at he
  rw [← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem casimirMixed (hd : 0 < d) (n : ℕ) :
    ∑ a : Diagram d n, casimirPairs (rows a) *
      (physicalWeight a ((d : ℝ)⁻¹ • (1 : CMatrix (Fin d)))).re =
      (n : ℝ)*d + n*((n : ℝ)-1)/d := by
  have hw (a : Diagram d n) : physicalWeight a ((d : ℝ)⁻¹ • (1 : CMatrix (Fin d))) =
      (multiplicity a : ℂ) * (sectorDim a d : ℂ) / (d : ℂ)^n := by
    have ht := planeWeight a (show (1 : CMatrix (Fin d))ᴴ * 1 = 1 by simp)
    simpa only [planeState,conjTranspose_one,Matrix.one_mul] using ht
  have ht := normalizedCasimirTrace hd n
  rw [← casimirLabelSum,Finset.sum_div] at ht
  have he := congrArg Complex.re ht
  rw [Complex.re_sum] at he
  rw [← show ((n : ℂ)*d + n*((n : ℂ)-1)/d).re = (n : ℝ)*d + n*((n : ℝ)-1)/d by
    exact congrArg Complex.re (show (n : ℂ)*d + n*((n : ℂ)-1)/d =
      ((n : ℝ)*d + n*((n : ℝ)-1)/d : ℝ) by push_cast; rfl)]
  rw [← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hw,← Complex.re_ofReal_mul]
  congr 1
  ring

end
end TrimmedKeyl487
