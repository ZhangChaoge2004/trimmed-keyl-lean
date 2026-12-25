import Papers.TrimmedKeyl487.HeightMarginal

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)

theorem untrimmedTail (ht : ρ.trace = 1) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    IsProbabilityMeasure (heightLaw hp n d) ∧
    (∀ (a : Diagram d n) (U : FlagUnitary d),
      (diagramBlock hp a).weight d U =
        (blockState (jointBlocks d n) a ρ * keylDensity (heights a) U).trace.re) ∧
    (heightLaw hp n d).real {z | K < columnHeight (rows z.1)} ≤ heightBase n K ^ K :=
  ⟨heightLawProbability hp ht n d,heightLawUntrimmed hp,
    (heightMarginal hp n d K).trans_le (heightMass hp ht n hk)⟩

end
end TrimmedKeyl487
