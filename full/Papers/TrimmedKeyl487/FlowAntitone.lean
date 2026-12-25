import Papers.TrimmedKeyl487.FlowTesting

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem flowAntitone {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht1 : t < 1) : AntitoneOn (flowIntegrated h A) (Set.Icc 0 t) := by
  intro r hr s hs hrs
  apply quadraticDeterminesOrder (flowIntegratedStar h ha s) (flowIntegratedStar h ha r)
  intro x
  let q := testQuadratic x
  have hd (u : ℝ) (hu : u < 1) :
      HasDerivAt (fun v => q (flowIntegrated h A v)) (q (flowTransport h A u)) u :=
    q.hasFDerivAt.comp_hasDerivAt u (flowTransportDerivative h ha hu)
  have hm : AntitoneOn (fun v => q (flowIntegrated h A v)) (Set.Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun v => q (flowTransport h A v))
      (convex_Icc _ _)
    · intro u hu; exact (hd u (hu.2.trans_lt ht1)).continuousAt.continuousWithinAt
    · intro u hu; exact (hd u ((interior_subset hu).2.trans_lt ht1)).hasDerivWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have he := testQuadraticMono x (flowTransportNonpos h ha hn hu'.1 (hu'.2.trans_lt ht1))
      rw [map_zero] at he
      exact he
  exact hm hr hs hrs

theorem flowIntegratedLeOne {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowIntegrated h A t ≤ 1 := by
  have he := flowAntitone h ha hn ht1 (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  rwa [flowIntegratedZero] at he

end
end TrimmedKeyl487
