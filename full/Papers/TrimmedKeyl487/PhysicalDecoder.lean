import Papers.TrimmedKeyl487.LiftProjector

open QIT Matrix ProbabilityTheory MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {m s H n : ℕ} {ε : ℝ}

def physicalLow (m : ℕ) (hs : 0 < s) (n h : ℕ) :=
  liftProjector ((levelIso m hs).tensorPower n) (lowProjector (ExcitedIndex m s) n h)

theorem physicalLowFacts (m : ℕ) (hs : 0 < s) (n h : ℕ) :
    (physicalLow m hs n h)ᴴ = physicalLow m hs n h ∧
    physicalLow m hs n h * physicalLow m hs n h = physicalLow m hs n h ∧
    (physicalLow m hs n h).trace = (Fintype.card (LowProfile (ExcitedIndex m s) n h) : ℂ) := by
  obtain ⟨ha,hb,hc⟩ := liftProjectorFacts ((levelIso m hs).tensorPower n)
    (P := lowProjector (ExcitedIndex m s) n h) lowSelf lowIdem
  exact ⟨ha,hb,hc.trans (lowTrace _ _ _)⟩

theorem physicalTail (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) (n h : ℕ) :
    ‖WithLp.toLp 2 ((1-physicalLow m hs n h) *ᵥ
      ((codeKet hs hsm he hu x).tensorPower n).amp)‖^2 =
      (binomial n (levelChance he hu)).real (Set.Ici (h+1)) := by
  have heq := tensorLiftAmp (levelIso m hs) (levelKet hs hsm he hu x)
    (codeKet hs hsm he hu x) (levelImage hs hsm he hu x) n
  rw [← heq,physicalLow,liftRestNorm,highNorm]
  exact tailBinomial _ (levelChance he hu) (levelZeroMass hs hsm he hu x) n h

theorem physicalTriangle (E : POVM (Fin H) (TensorPower (BookSpace m s) n)) (C : MatrixBook m s H)
    (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hn : (n:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100) :
    let h := trimCount (m*s)
    let P := physicalLow m hs n h
    let a := Real.sqrt ((∑ i, (((codeKet hs hsm he hu (C.word i)).tensorPower n).state.matrix *
      E.effects i).trace.re) / (H:ℝ))
    let b := Real.sqrt ((∑ i, (E.effects i * P).trace.re) / (H:ℝ)) + 1/10
    a ≤ b ∧ b ≤ Real.sqrt (((m*s+h).choose h:ℝ) / H) + 1/10 := by
  dsimp only
  let V := (levelIso m hs).tensorPower n
  let D := E.compressByIsometry V.matrix V.isometry
  have ha := levelTriangle D C hs hsm he hu hn
  have hb := decoderDimension D (trimCount (m*s))
  unfold D V at ha hb
  simp_rw [compressedTrace hs hsm he hu E,compressedProjectTrace] at ha
  simp_rw [compressedProjectTrace] at hb
  exact ⟨ha,hb⟩

end
end TrimmedKeyl487
