import Papers.TrimmedKeyl487.RoundOrbit

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem roundTraceNorm (U V : FlagUnitary d) :
    traceNorm (orbitOutput h U - orbitOutput h V) ≤
      donationMass h * (2 * ‖U.val - V.val‖) := by
  obtain ⟨W,hw⟩ := traceNorm_variational_exists_unitary_abs_trace
    (orbitOutput h U - orbitOutput h V)
  rw [← hw]
  exact roundOrbit h U V W

end
end TrimmedKeyl487
