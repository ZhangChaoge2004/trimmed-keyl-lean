import Papers.TrimmedKeyl487.HeightLaw

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)

theorem heightMarginal (n L K : ℕ) :
    (heightLaw hp n L).real {z | K < columnHeight (rows z.1)} = lossMass ρ n K 1 := by
  let s : Set (Outcome d n) := {z | K < columnHeight (rows z.1)}
  let g := s.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet s :=
    measurable_fst (show MeasurableSet {a : Diagram d n | K < columnHeight (rows a)}
      from Set.Finite.measurableSet (Set.toFinite _))
  have hg (a : Diagram d n) (U : FlagUnitary d) : g (a,U) =
      if 1 ≤ loss a K then 1 else 0 := by
    by_cases ha : K < columnHeight (rows a)
    · have ht : 1 ≤ loss a K := (lossPositiveIff a K).mpr ha
      simp [g,s,ha,ht]
    · have ht : ¬ 1 ≤ loss a K := fun h => ha ((lossPositiveIff a K).mp h)
      simp [g,s,ha,ht]
  have hc (a : Diagram d n) : Continuous (fun U => g (a,U)) := by
    simp_rw [hg]
    exact continuous_const
  have hh := (TKBounds.cartanJointIntegral (fun a : Diagram d n => diagramBlock hp a) L g hc).2
  rw [← integral_indicator_one hm]
  refine hh.trans ?_
  rw [lossMass,lossSet,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [hg]
  have he (U : FlagUnitary d) : (diagramBlock hp a).weight L U =
      trimDensity (heights a) L (blockState (jointBlocks d n) a ρ) U := (trimDensityFlag _ _ _ _).symm
  simp_rw [he]
  split
  · simp only [one_mul,trimMass,jointProbability]
  · simp

end
end TrimmedKeyl487
