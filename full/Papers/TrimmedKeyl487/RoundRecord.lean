import Papers.TrimmedKeyl487.FlagNet

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def roundRecord (R : FlagUnitary d → FlagUnitary d) (z : Outcome d n) : Outcome d n :=
  (z.1,R z.2)

theorem roundRecordMeas {R : FlagUnitary d → FlagUnitary d} (hm : Measurable R) :
    Measurable (roundRecord (n:=n) R) :=
  measurable_fst.prodMk (hm.comp measurable_snd)

theorem roundRecordFinite {R : FlagUnitary d → FlagUnitary d} (hf : (range R).Finite) :
    (range (roundRecord (n:=n) R)).Finite := by
  refine ((finite_univ (α:=Diagram d n)).prod hf).subset ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨mem_univ _,mem_range_self _⟩

end
end TrimmedKeyl487
