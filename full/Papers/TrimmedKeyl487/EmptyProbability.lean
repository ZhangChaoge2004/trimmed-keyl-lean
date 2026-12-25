import Papers.TrimmedKeyl487.ColumnBranch
import Papers.TrimmedKeyl487.LabelMass

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

theorem emptyProbability [NeZero n] (hn : 144 < n) :
    let J := (1:CMatrix (Fin n))
    let a := singleColumnLabel n
    (planeState J).trace = 1 ∧
    0 < (recordLaw (planePositive J) n).real {(a,1)} ∧
    decoder (a,1) = (n:ℂ)⁻¹ • (1:CMatrix (Fin n)) := by
  have ht : 0 < n := by omega
  have hj : (1:CMatrix (Fin n))ᴴ * 1 = 1 := by simp
  have hz := columnBranch (columnCutoff hn)
  have he := emptyBranch _ ht hz 1
  refine ⟨planeTrace hj ht,?_,?_⟩
  · rw [emptyAtomMass _ ht hz,planeWeight _ hj]
    have hm := multiplicityPos (singleColumnLabel n)
    have hd := (sectorDimPositive (singleColumnLabel n) n).mpr
      ((gridFitsIff _ _).mp (gridFits _))
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    positivity
  · rw [← he.2.2.2.2.1]
    exact he.2.2.2.2.2.2

end
end TrimmedKeyl487
