import Papers.TrimmedKeyl487.AmbientFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

open QIT Matrix
open scoped Topology Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ}

def flagRegular (g : FlagUnitary d → ℂ) : Prop :=
  ∀ U : FlagUnitary d, ∃ S ∈ 𝓝 U.val, ∃ f : CMatrix (Fin d) → ℂ,
    ContDiffOn ℝ 1 f S ∧ ∀ V : FlagUnitary d, V.val ∈ S → f V.val = g V

theorem restrictRegular {f : CMatrix (Fin d) → ℂ} (hf : ContDiff ℝ 1 f) :
    flagRegular (fun U => f U.val) := by
  intro U
  exact ⟨Set.univ,Filter.univ_mem,f,hf.contDiffOn,fun _ _ => rfl⟩

end
end TrimmedKeyl487
