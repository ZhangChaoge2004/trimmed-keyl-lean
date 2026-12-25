import Papers.TrimmedKeyl487.ComplexFourth

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def crossVariance (f : ℕ) : ℝ := 1 / (2*(f:ℝ))

theorem crossEntryLaw (i : Fin f × Fin f) :
    MeasurePreserving (crossEntry i) (gueLaw (2*f)) (complexNormal (2*(f:ℝ≥0))⁻¹) :=
  (measurePreserving_eval (fun _ => complexNormal (2*(f:ℝ≥0))⁻¹) i).comp (crossJoint f)

theorem crossIndependent (f : ℕ) : iIndepFun crossEntry (gueLaw (2*f)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (crossEntryMeasurable i).aemeasurable)]
  simp only [(crossJoint f).map_eq,(crossEntryLaw _).map_eq]

theorem crossCentered (i : Fin f × Fin f) : (∫ X, crossEntry i X ∂gueLaw (2*f)) = 0 := by
  have he := integral_map (μ := gueLaw (2*f)) (crossEntryMeasurable i).aemeasurable
    (measurable_id' (α := ℂ)).aestronglyMeasurable
  rw [(crossEntryLaw i).map_eq,complexNormalZero] at he
  exact he.symm

theorem crossSecond (i : Fin f × Fin f) :
    Integrable (fun X => ‖crossEntry i X‖^2) (gueLaw (2*f)) ∧
    (∫ X, ‖crossEntry i X‖^2 ∂gueLaw (2*f)) = crossVariance f := by
  have h := gueEntrySecond (halfSplit f (.inl i.1)) (halfSplit f (.inr i.2))
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem crossFourth (i : Fin f × Fin f) :
    Integrable (fun X => ‖crossEntry i X‖^4) (gueLaw (2*f)) ∧
    (∫ X, ‖crossEntry i X‖^4 ∂gueLaw (2*f)) = 2*crossVariance f^2 := by
  have hm : Measurable (fun z : ℂ => ‖z‖^4) := by fun_prop
  obtain ⟨hi,he⟩ := complexNormalFourth (2*(f:ℝ≥0))⁻¹
  refine ⟨(crossEntryLaw i).integrable_comp_of_integrable hi,?_⟩
  have ha := integral_map (μ := gueLaw (2*f)) (crossEntryMeasurable i).aemeasurable
    hm.aestronglyMeasurable
  rw [(crossEntryLaw i).map_eq,he] at ha
  simpa [crossVariance,one_div] using ha.symm

end
end TrimmedKeyl487
