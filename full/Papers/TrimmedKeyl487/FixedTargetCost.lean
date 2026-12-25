import Papers.TrimmedKeyl487.FixedTargetTest
import Papers.TrimmedKeyl487.ConfidenceCopies

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y] {N n : ℕ} {ε δ : ℝ}
variable (E : GeneralPOVM Y (TensorPower I N)) (D : Kernel Y ℝ) [IsMarkovKernel D]

theorem fixedTargetHelstrom {v w : PureVector I} (h : v.overlap w = 0)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (ha : fixedTargetAccuracy E D v ε δ) :
    (1-Real.sqrt (1-(1-8*ε^2)^(2*N)))/2 ≤ δ := by
  obtain ⟨ψ,φ,hp,hq,hov⟩ := fidelityGap h he hs
  obtain ⟨T,hT⟩ := fidelityThresholdTest E D
  have hprob (ρ : State I) :=
    bornProb E (tensorPowMatrix_posSemidef ρ.pos N) (densityCopies ρ.pos ρ.trace_eq_one N).2
  have h1 : 1-δ ≤ (tensorPowMatrix ψ.state.matrix N * T.acceptRhoEffect).trace.re := by
    rw [← hT]
    have := hprob ψ.state
    refine (ha ψ.state).trans (measureReal_mono fun x hx => ?_)
    change |x - ψ.state.squaredFidelity v.state| ≤ ε at hx
    change 1/2 < x
    linarith only [hp,(abs_le.mp hx).1]
  have h2 : (tensorPowMatrix φ.state.matrix N * T.acceptRhoEffect).trace.re ≤ δ := by
    rw [← hT]
    have := hprob φ.state
    have hc : 1-δ ≤ (D ∘ₘ bornMeasure E (tensorPowMatrix_posSemidef φ.state.pos N)).real
        (Ioi (1/2))ᶜ := by
      refine (ha φ.state).trans (measureReal_mono fun x hx => ?_)
      change |x - φ.state.squaredFidelity v.state| ≤ ε at hx
      change ¬ 1/2 < x
      linarith only [hq,(abs_le.mp hx).2]
    rw [probReal_compl_eq_one_sub measurableSet_Ioi] at hc
    linarith
  have ht := pureHelstrom ψ φ N T
  rw [hov,← pow_mul,Matrix.sub_mul,trace_sub,Complex.sub_re] at ht
  linarith only [h1,h2,ht]

theorem fixedTargetCost {v w : PureVector I} (h : v.overlap w = 0)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ha : fixedTargetAccuracy E D v ε δ) :
    Real.log (1/δ)/ε^2 ≤ 300*N :=
  (confidenceCopies hd hu he hs (fixedTargetHelstrom E D h he hs ha)).2

end
end TrimmedKeyl487
