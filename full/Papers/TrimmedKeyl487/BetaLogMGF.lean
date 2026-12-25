import Papers.TrimmedKeyl487.BetaLogOdds

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaLogWindow (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < a+t ∧ 0 < b-t := by
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos ha) hb] with t ht
  exact ⟨by linarith [ht.1],sub_pos.mpr ht.2⟩

theorem betaExpInterior (ha : 0 < a) (hb : 0 < b) :
    0 ∈ interior (integrableExpSet logOdds (betaMeasure a b)) := by
  rw [mem_interior_iff_mem_nhds]
  exact (betaLogWindow ha hb).mono fun _ ht => (betaLogExp ha hb ht.1 ht.2).1

theorem betaLogIntegrable (ha : 0 < a) (hb : 0 < b) :
    Integrable logOdds (betaMeasure a b) :=
  integrable_of_mem_interior_integrableExpSet (betaExpInterior ha hb)

theorem betaLogMGF (ha : 0 < a) (hb : 0 < b) :
    mgf logOdds (betaMeasure a b) =ᶠ[𝓝 0]
      fun t => Real.Gamma (a+t)/Real.Gamma a * (Real.Gamma (b-t)/Real.Gamma b) := by
  filter_upwards [betaLogWindow ha hb] with t ht
  rw [(betaLogExp ha hb ht.1 ht.2).2,betaRatio,beta,beta,
    show a+t+(b+ -t)=a+b by ring]
  have hp := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h1 := Real.Gamma_pos_of_pos ha
  have h2 := Real.Gamma_pos_of_pos hb
  rw [← sub_eq_add_neg]
  field_simp

end
end TrimmedKeyl487
