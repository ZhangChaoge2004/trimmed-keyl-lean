import Papers.TrimmedKeyl487.QRIntegration
import Papers.TrimmedKeyl487.KeylDrift

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

def qrRealRegular (g : FlagUnitary d → ℝ) : Prop :=
  ∀ U : FlagUnitary d, ∃ S ∈ nhds U.val, ∃ f : CMatrix (Fin d) → ℝ,
    ContDiffOn ℝ 1 f S ∧ ∀ V : FlagUnitary d, V.val ∈ S → f V.val = g V

theorem qrRealCast {g : FlagUnitary d → ℝ} (hg : qrRealRegular g) :
    flagRegular (fun U => (g U : ℂ)) := by
  intro U
  obtain ⟨S,hs,f,hf,he⟩ := hg U
  exact ⟨S,hs,fun A => (f A : ℂ),Complex.ofRealCLM.contDiff.comp_contDiffOn hf,
    fun V hv => congrArg Complex.ofReal (he V hv)⟩

theorem qrRealDirection (hb : B.IsHermitian) {g : FlagUnitary d → ℝ} (hg : qrRealRegular g)
    (U : FlagUnitary d) :
    flagCurveDerivative hb (fun V => (g V : ℂ)) U =
      Complex.ofReal (deriv (fun s => g (flagCurve hb U s)) 0) := by
  have ht := qrWeightVelocity hb (qrRealCast hg) U
  have hr : HasDerivAt (fun s => g (flagCurve hb U s))
      (flagCurveDerivative hb (fun V => (g V : ℂ)) U).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ht
  rw [hr.deriv]
  exact ht.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr)

end
end TrimmedKeyl487
