import Papers.TrimmedKeyl487.Permutation
import QIT.Util.Matrix.PosSqrt

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

def factorMatrix (A : I → CMatrix ι) : CMatrix (I → ι) :=
  fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq I] [DecidableEq ι] [Fintype ι] in
theorem factorEntry (A : I → CMatrix ι) (x y : I → ι) :
    factorMatrix A x y = ∏ i, A i (x i) (y i) := rfl

omit [Fintype ι] [DecidableEq I] in
theorem factorOne : factorMatrix (fun _ : I => (1 : CMatrix ι)) = 1 := by
  ext x y
  simp only [factorEntry,Matrix.one_apply,Finset.prod_boole,funext_iff,Finset.mem_univ,true_implies]

omit [DecidableEq ι] in
theorem factorMul (A B : I → CMatrix ι) :
    factorMatrix (fun i => A i * B i) = factorMatrix A * factorMatrix B := by
  ext x y
  simp only [factorEntry,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

omit [DecidableEq I] [DecidableEq ι] [Fintype ι] in
theorem factorStar (A : I → CMatrix ι) :
    (factorMatrix A)ᴴ = factorMatrix (fun i => (A i)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply,factorEntry,star_prod]

theorem factorPositive {A : I → CMatrix ι} (hp : ∀ i, (A i).PosSemidef) :
    (factorMatrix A).PosSemidef := by
  let B := fun i => psdSqrt (A i)
  have he : (factorMatrix B)ᴴ * factorMatrix B = factorMatrix A := by
    rw [factorStar,← factorMul]
    congr 1
    funext i
    exact (congrArg (fun C => C * psdSqrt (A i)) (psdSqrt_isHermitian (A i)).eq).trans
      (psdSqrt_mul_self_of_posSemidef (hp i))
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq ι] in
theorem factorTrace (A : I → CMatrix ι) :
    (factorMatrix A).trace = ∏ i, (A i).trace := by
  simp only [trace,diag_apply,factorEntry]
  rw [Fintype.prod_sum]

omit [DecidableEq ι] in
theorem factorPair (A B : I → CMatrix ι) :
    (factorMatrix A * factorMatrix B).trace = ∏ i, (A i * B i).trace := by
  rw [← factorMul,factorTrace]

end
end TrimmedKeyl487
