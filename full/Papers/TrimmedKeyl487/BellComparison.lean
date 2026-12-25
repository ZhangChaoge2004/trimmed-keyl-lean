import Papers.TrimmedKeyl487.BellLower
import Papers.TrimmedKeyl487.BellCost

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y] {N n : ℕ} {ε δ : ℝ}
variable (E : GeneralPOVM Y (TensorPower I N)) (D : Kernel Y ℝ) [IsMarkovKernel D]

theorem bellComparison (hn : 0 < n) (u : Fin n → Bool)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    (∀ v w : PureVector (PairSide n), (bellFamily u).state ≠ (v.prod w).state) ∧
    (∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 4 * (Real.log (2/δ)/ε^2) ∧
      ∀ (ρ : State (BellIndex n)) (b : Fin n → Bool),
        1-δ ≤ (localLaw (finiteCopies (bellPauli n) N) (ρ.tensorPower N)).real
          {z | |localAverage (bellValue b) z - ρ.squaredFidelity (bellFamily b).state| ≤ ε}) ∧
    (∀ (N : ℕ) (M : GeneralPOVM Y (TensorPower (BellIndex n) N))
      (K : Kernel Y ℝ) [IsMarkovKernel K],
      fixedTargetAccuracy M K (bellFamily u) ε δ → Real.log (2/δ)/ε^2 ≤ 600*N) := by
  refine ⟨bellEntangled hn u,?_,fun _ M K _ => bellLower hn u M K he hs hd hu⟩
  obtain ⟨k,hk,hc,h⟩ := bellCost (M:=1) le_rfl he (by linarith) hd (by linarith)
  refine ⟨k,hk,by simpa using hc,fun ρ b => ?_⟩
  exact (h n ρ (fun _ => b)).2.trans (measureReal_mono fun _ hz => hz 0)

end
end TrimmedKeyl487
