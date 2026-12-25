import Papers.TrimmedKeyl487.StabilizerColumn

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stabilizerUnitary {W : FlagUnitary d} (hw : W ∈ rowStabilizer h) (b : Fin k) :
    W.val.submatrix (insideRow h b) (insideRow h b) ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have he := stabilizerMinorMul h hw b (insideRow h b) W.valᴴ
  rw [show W.valᴴ * W.val = 1 from (Unitary.mem_iff.mp W.property).1] at he
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,← he]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.one_apply,insideRow,Fin.castLE_inj]

theorem stabilizerPhase {W : FlagUnitary d} (hw : W ∈ rowStabilizer h) :
    ∃ χ : ℂ, χ * star χ = 1 ∧ ∀ (U : CMatrix (Fin d)) (I : FlagIndices h),
      TKBounds.flagAmplitude h (U*W.val) I = TKBounds.flagAmplitude h U I * χ := by
  let z := fun b => (W.val.submatrix (insideRow h b) (insideRow h b)).det
  have hz (b : Fin k) : z b * star (z b) = 1 :=
    (Unitary.mem_iff.mp (Matrix.det_of_mem_unitary (stabilizerUnitary h hw b))).2
  refine ⟨∏ b, z b, ?_, ?_⟩
  · rw [star_prod,← Finset.prod_mul_distrib]
    simp only [hz,Finset.prod_const_one]
  · intro U I
    unfold TKBounds.flagAmplitude
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    exact (congrArg Matrix.det (stabilizerMinorMul h hw b (I b) U)).trans (Matrix.det_mul _ _)

end
end TrimmedKeyl487
