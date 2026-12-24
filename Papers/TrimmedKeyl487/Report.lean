import Papers.TrimmedKeyl487.Output

open QIT Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K N : ℕ)

/-- 记录空图时使用恒等结果。 -/
def recordedFlag (U : FlagUnitary d) : FlagUnitary d :=
  if ∑ b, (shortCols h K b).val = 0 then 1 else U

def reportMatrix (U : FlagUnitary d) : CMatrix (Fin d) :=
  (N : ℂ)⁻¹ • orbitOutput (shortCols h K) U +
    ((discarded h K : ℂ) / (N * (d : ℂ))) • (1 : CMatrix (Fin d))

theorem reportHermitian (U : FlagUnitary d) : (reportMatrix h K N U).IsHermitian := by
  rw [IsHermitian,reportMatrix,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    (orbitOutputStar _ _).eq]
  simp

theorem reportTrace (hh : Antitone h) (hs : ∑ b, (h b).val = N)
    (hd : 0 < d) (hn : 0 < N) (U : FlagUnitary d) : (reportMatrix h K N U).trace = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : ((∑ b, (shortCols h K b).val : ℕ) : ℂ) + discarded h K = N := by
    exact_mod_cast (trimmedSize h hh K).symm.trans hs
  rw [reportMatrix,trace_add,trace_smul,trace_smul,orbitOutputTrace,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul]
  field_simp
  linear_combination he

theorem orbitEmpty (he : ∑ b, (h b).val = 0) (U : FlagUnitary d) : orbitOutput h U = 0 := by
  rw [orbitOutput,donationEmpty h he,show diagonal (0 : Fin d → ℂ) = 0 from diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem reportEmpty (hh : Antitone h) (hs : ∑ b, (h b).val = N)
    (hn : 0 < N) (he : ∑ b, (shortCols h K b).val = 0) (U : FlagUnitary d) :
    reportMatrix h K N U = (d : ℂ)⁻¹ • (1 : CMatrix (Fin d)) := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj := (trimmedSize h hh K).symm.trans hs
  rw [he,zero_add] at hj
  rw [reportMatrix,orbitEmpty _ he,smul_zero,zero_add,hj,← div_div,div_self hn',one_div]

theorem recordedReport (U : FlagUnitary d) :
    reportMatrix h K N (recordedFlag h K U) = reportMatrix h K N U := by
  unfold recordedFlag
  split
  · rename_i he
    rw [reportMatrix,reportMatrix,orbitEmpty _ he,orbitEmpty _ he]
  · rfl

theorem reportTraceless (U : FlagUnitary d) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hz : A.trace = 0) :
    (reportMatrix h K N U * A).trace.re =
      TKBounds.sectorRead (shortCols h K) A U / N := by
  rw [reportMatrix,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_add,trace_smul,trace_smul,hz,smul_zero,add_zero,smul_eq_mul]
  simp [Complex.mul_re,← Complex.ofReal_natCast,← Complex.ofReal_inv,orbitReadReal _ _ ha,
    div_eq_mul_inv,mul_comm]

theorem reportContinuous : Continuous (reportMatrix h K N) := by
  unfold reportMatrix orbitOutput
  fun_prop

theorem readJoint : Continuous (fun p : FlagUnitary d × CMatrix (Fin d) =>
    (reportMatrix h K N p.1 * p.2).trace.re) := by
  have hc := reportContinuous h K N
  unfold Matrix.trace
  fun_prop

end
end TrimmedKeyl487
