import Papers.TrimmedKeyl487.RetainedShapeMoment

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem splitCrossCommute {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : CMatrix ι) (B : CMatrix κ) :
    Commute (A ⊗ₖ (1 : CMatrix κ)) ((1 : CMatrix ι) ⊗ₖ B) := by
  show _ * _ = _ * _
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem splitFourCommute [NeZero d] (s : Fin k → Fin (d+1)) (l : Fin n → Fin (d+1))
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    List.Pairwise Commute
      [modelGen s A ⊗ₖ (1 : CMatrix (ModelIndex l)), modelGen s (A*A) ⊗ₖ 1,
       1 ⊗ₖ modelGen l A, 1 ⊗ₖ modelGen l (A*A)] := by
  have hs := (flowCommute s ha).eq
  have hl := (flowCommute l ha).eq
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,List.Pairwise.nil,splitCrossCommute,true_and]
  all_goals
    constructor <;> show _ * _ = _ * _ <;> simp only [← mul_kronecker_mul,hs,hl]

end
end TrimmedKeyl487
