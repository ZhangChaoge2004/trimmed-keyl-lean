import Papers.TrimmedKeyl487.RSKShapeTotal

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskDiagonalLaw (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) = (physicalWeight a (diagState p)).re := by
  apply (rskPhysicalBound p hp a).eq_of_not_lt
  intro h
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => rskPhysicalBound p hp b)
    ⟨a,Finset.mem_univ _,h⟩
  rw [rskShapeSum p hn,rskDiagonalSum p hn] at hlt
  exact (lt_irrefl _ hlt)

theorem rskPhysicalFactor (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    (physicalWeight a ρ).re = (multiplicity a : ℝ) * (repAction a ρ).trace.re := by
  rw [physicalWeight,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

end TrimmedKeyl487
