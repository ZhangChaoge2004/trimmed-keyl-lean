import Papers.TrimmedKeyl487.RSKShapeEvent
import Papers.TrimmedKeyl487.ShapeDecay

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskLossLaw {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (n K v : ℕ) :
    lossMass ρ n K v =
      rskProb hp.isHermitian.eigenvalues (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) K) := by
  rw [lossMass,rskShapeEvent hp ht]
  simp only [memLoss]

theorem rskPhysicalEmpty {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {K v : ℕ} (hv : 0 < v) (h : d ≤ K ∨ n < v) : lossMass ρ n K v = 0 := by
  rw [rskLossLaw hp ht,rskEmptyTail _ hv h]

end TrimmedKeyl487
