import Papers.TrimmedKeyl487.DimensionRatio
import Papers.TrimmedKeyl487.DecoderTriangle

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {m s H n : ℕ} {ε : ℝ}

theorem decoderDimension (E : POVM (Fin H) (TensorPower (Level m s) n)) (h : ℕ) :
    Real.sqrt ((∑ i, (E.effects i * lowProjector (ExcitedIndex m s) n h).trace.re) /
      (H:ℝ)) + 1/10 ≤
      Real.sqrt (((m*s+h).choose h:ℝ) / H) + 1/10 := by
  rw [totalProject,lowTrace,Complex.natCast_re]
  have hh := lowProfileCard (ExcitedIndex m s) n h
  simp only [ExcitedIndex,Fintype.card_prod,Fintype.card_fin] at hh
  gcongr

theorem levelTriangle (E : POVM (Fin H) (TensorPower (Level m s) n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hn : (n:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100) :
    Real.sqrt ((∑ i, (((levelKet hs hsm he hu (C.word i)).tensorPower n).state.matrix *
      E.effects i).trace.re) / (H:ℝ)) ≤
    Real.sqrt ((∑ i, (E.effects i * lowProjector (ExcitedIndex m s) n
      (trimCount (m*s))).trace.re) / (H:ℝ)) + 1/10 :=
  decoderTriangle E (fun i => (levelKet hs hsm he hu (C.word i)).tensorPower n)
    lowSelf lowIdem (fun i => discardNorm hs hsm he hu (C.word i) n hn)

theorem strictDecoder (E : POVM (Fin H) (TensorPower (Level m s) n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hk : 94 ≤ m*s) (hH : (1/2:ℝ) * Real.exp (↑(m*s)/64) ≤ H)
    (hn : (n:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100) :
    (∑ i, (((levelKet hs hsm he hu (C.word i)).tensorPower n).state.matrix *
      E.effects i).trace.re) / (H:ℝ) < 2/3 := by
  have hh := (levelTriangle E C hs hsm he hu hn).trans (decoderDimension E _)
  have hc := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2).trans_lt (smallDimension hk hH)
  rw [Real.sq_sqrt'] at hc
  exact (le_max_left _ _).trans_lt hc

end
end TrimmedKeyl487
