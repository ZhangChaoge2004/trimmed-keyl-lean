import Papers.TrimmedKeyl487.RSKShapeLaw
import Mathlib.Data.Fin.Tuple.Sort

open QIT QIT.TensorPower Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskSortedLaw {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Equiv.Perm (Fin d), Antitone (hp.isHermitian.eigenvalues ∘ σ) ∧
      ∀ (n : ℕ) (a : Diagram d n),
        (labelProjection (physicalBlocks d n) a * tensorPowMatrix ρ n).trace =
          (rskProb (hp.isHermitian.eigenvalues ∘ σ) (fun w => rskDiagram w = a) : ℂ) := by
  let w := fun i => OrderDual.toDual (hp.isHermitian.eigenvalues i)
  refine ⟨Tuple.sort w,fun _ _ h => Tuple.monotone_sort w h,?_⟩
  intro n a
  rw [rskLetterPerm _ (fun i => hp.eigenvalues_nonneg i) (rskSpectrumSum _ ht),rskLabelLaw hp ht]

theorem rskSchurTrace (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (a : Diagram d n) :
    (rskProb p (fun w => rskDiagram w = a) : ℂ) =
      (Fintype.card (StandardTableau a) : ℂ) * (repAction a (diagState p)).trace := by
  rw [rskDiagonalLaw p hp hn,rskRecordingCount]
  change ((physicalWeight a (diagState p)).re : ℂ) = physicalWeight a (diagState p)
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (physicalWeightNonneg a (diagPositive hp))).2

end TrimmedKeyl487
