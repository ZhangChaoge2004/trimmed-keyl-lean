import Papers.TrimmedKeyl487.RSKSpectralTrace

open QIT QIT.TensorPower Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskShapeLaw {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (a : Diagram d n) :
    (physicalWeight a ρ).re =
      rskProb hp.isHermitian.eigenvalues (fun w => rskDiagram w = a) := by
  rw [rskDiagonalLaw _ (fun i => hp.eigenvalues_nonneg i) (rskSpectrumSum _ ht),
    rskPhysicalFactor,rskPhysicalFactor,rskSpectralTrace hp.isHermitian]

theorem rskLabelLaw {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (a : Diagram d n) :
    (labelProjection (physicalBlocks d n) a * tensorPowMatrix ρ n).trace =
      (rskProb hp.isHermitian.eigenvalues (fun w => rskDiagram w = a) : ℂ) := by
  rw [physicalLabelMass a hp.isHermitian,← rskShapeLaw hp ht]
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (physicalWeightNonneg a hp)).2.symm

theorem rskLetterPerm (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (a : Diagram d n) (σ : Equiv.Perm (Fin d)) :
    rskProb (p ∘ σ) (fun w => rskDiagram w = a) = rskProb p (fun w => rskDiagram w = a) := by
  have hs : ∑ i, (p ∘ σ) i = 1 := (Equiv.sum_comp σ p).trans hn
  rw [rskDiagonalLaw (p ∘ σ) (fun i => hp (σ i)) hs,rskDiagonalLaw p hp hn,
    rskPhysicalFactor,rskPhysicalFactor,rskPermTrace]

end TrimmedKeyl487
