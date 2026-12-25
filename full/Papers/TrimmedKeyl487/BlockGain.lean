import Papers.TrimmedKeyl487.PolarTest

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

theorem blockReadRaw (U : Rotation f) (A W D : CMatrix (Fin f)) :
    (polarBlock U * fromBlocks A W Wᴴ D).trace.re =
      (fromBlocks A W Wᴴ D).trace.re + 2 * (U.valᴴ * W).trace.re := by
  have he : (U.val * Wᴴ).trace.re = (U.valᴴ * W).trace.re := by
    rw [trace_mul_comm U.val]
    have hh : Wᴴ * U.val = (U.valᴴ * W)ᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [hh,trace_conjTranspose]
    rfl
  rw [polarBlock,fromBlocks_multiply,sumTrace,sumTrace,Matrix.one_mul,Matrix.one_mul,
    trace_add,trace_add]
  simp only [Complex.add_re,he]
  ring

theorem blockRead (U : Rotation f) {Z : CMatrix (Fin f ⊕ Fin f)} (hz : Z.IsHermitian) :
    (polarBlock U * Z).trace.re = Z.trace.re + 2 * (U.valᴴ * Z.toBlocks₁₂).trace.re := by
  have he : Z.toBlocks₂₁ = Z.toBlocks₁₂ᴴ := by
    ext i j
    exact (congrFun (congrFun hz.eq (Sum.inr i)) (Sum.inl j)).symm
  have hh := blockReadRaw U Z.toBlocks₁₁ Z.toBlocks₁₂ Z.toBlocks₂₂
  rw [← he,fromBlocks_toBlocks] at hh
  exact hh

theorem polarTestRead (U : Rotation f) {X : CMatrix (Fin (2*f))} (hx : X.IsHermitian) :
    (polarTest U * X).trace.re = (1/2 : ℝ) * X.trace.re + (U.valᴴ * crossBlock X).trace.re := by
  have he : ((polarBlock U).submatrix (halfSplit f).symm (halfSplit f).symm * X).trace =
      (polarBlock U * splitBlocks X).trace := by
    rw [← permutedTrace (halfSplit f) (_ * X),
      ← submatrix_mul_equiv _ _ _ (halfSplit f)]
    simp [splitBlocks,submatrix_submatrix]
  have hx' : (splitBlocks X).IsHermitian := hx.submatrix _
  have ht : (splitBlocks X).trace = X.trace := permutedTrace _ _
  rw [polarTest,Matrix.smul_mul,trace_smul,he,Complex.real_smul,Complex.re_ofReal_mul,
    blockRead U hx',ht,crossBlock]
  ring

theorem blockGain (t : f < 2*f) {X : CMatrix (Fin (2*f))} (hx : X ∈ simpleHerm (2*f)) :
    (1/2 : ℝ) * X.trace.re + traceNorm (crossBlock X) ≤ (topPlane t X * X).trace.re := by
  obtain ⟨U,hu⟩ := blockPolar (crossBlock X)
  have he := (topMax t hx).2 (polarTest U) (polarTestPlane U)
  rw [polarTestRead U hx.1,hu] at he
  exact he

theorem gueBlockGain (t : f < 2*f) :
    ∀ᵐ X ∂gueLaw (2*f),
      (1/2 : ℝ) * X.trace.re + traceNorm (crossBlock X) ≤ (topPlane t X * X).trace.re :=
  (simpleFull (Nat.zero_lt_of_lt t)).mono fun _ hx => blockGain t hx

end
end TrimmedKeyl487
