import Papers.TrimmedKeyl487.FactorMatrix
import QIT.Core.POVMProbability

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem factorSum (A : I → J → CMatrix K) :
    ∑ z : I → J, factorMatrix (fun i => A i (z i)) =
      factorMatrix (fun i => ∑ x, A i x) := by
  ext x y
  simp only [Matrix.sum_apply,factorEntry]
  rw [Fintype.prod_sum]

def productLocal (A : I → POVM J K) : POVM (I → J) (I → K) where
  effects z := factorMatrix fun i => (A i).effects (z i)
  pos z := factorPositive fun i => (A i).pos _
  sum_eq_one := by rw [factorSum (fun i => (A i).effects)]; simp only [POVM.sum_eq_one,factorOne]

omit [Fintype J] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem factorWeight (A : I → J → CMatrix K) (w : I → J → ℝ) (z : I → J) :
    ((∏ i, w i (z i) : ℝ) : ℂ) • factorMatrix (fun i => A i (z i)) =
      factorMatrix (fun i => (w i (z i) : ℂ) • A i (z i)) := by
  ext x y
  simp only [factorEntry,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_prod,Finset.prod_mul_distrib]

theorem productLocalRead (A : I → POVM J K) (w : I → J → ℝ) :
    ∑ z, ((∏ i, w i (z i) : ℝ) : ℂ) • (productLocal A).effects z =
      factorMatrix (fun i => ∑ x, (w i x : ℂ) • (A i).effects x) := by
  rw [← factorSum (fun i x => (w i x : ℂ) • (A i).effects x)]
  exact Finset.sum_congr rfl fun z _ => factorWeight (fun i => (A i).effects) w z

end
end TrimmedKeyl487
