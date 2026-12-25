import Papers.TrimmedKeyl487.Unitary
import Papers.TrimmedKeyl487.UnitFlag

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem unitFlagExt {ι : Type} {B C : Matrix ι (ModelIndex h) ℂ}
    (heu : ∀ U : FlagUnitary d, B *ᵥ unitFlag h U = C *ᵥ unitFlag h U) : B = C := by
  have hsc : unitScale h ≠ 0 := by
    have hp : (0:ℝ) < flagNormFactor h := by exact_mod_cast normFactorPositive h
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
  have he (x : FlagIndices h → ℂ) (hx : x ∈ flagSpan h) :
      B *ᵥ ((modelBasis h)ᴴ *ᵥ x) = C *ᵥ ((modelBasis h)ᴴ *ᵥ x) := by
    rw [flagOrbitEq,unitaryFlags] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U,rfl⟩ := hx
      have hh := heu U
      rw [unitFlag,mulVec_smul,mulVec_smul] at hh
      have hh' := congrArg (fun x => (unitScale h)⁻¹ • x) hh
      simpa only [inv_smul_smul₀ hsc,modelFlag] using hh'
    | zero => simp
    | add x y _ _ hx hy => simp only [mulVec_add,hx,hy]
    | smul a x _ hx => simp only [mulVec_smul,hx]
  apply Matrix.ext_of_mulVec_single
  intro j
  have hv := he ((modelBasis h).col j) (basisCol _ j)
  have hb : (modelBasis h)ᴴ * modelBasis h = 1 := basisIso _
  rw [← mulVec_single_one,mulVec_mulVec (Pi.single j (1:ℂ)),hb,one_mulVec] at hv
  exact hv

end
end TrimmedKeyl487
