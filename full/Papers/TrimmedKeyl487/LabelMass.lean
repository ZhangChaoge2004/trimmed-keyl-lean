import Papers.TrimmedKeyl487.Sector
import Papers.TrimmedKeyl487.DensityLaw

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b r : ℕ} {Y : Type} [MeasurableSpace Y]

theorem refinedLabel (M : GeneralPOVM Y (Word d n)) (a : Diagram d n) :
    (schurRefinement M).effect (Prod.fst ⁻¹' {a}) = schurProjector a := by
  change refinedVector M _ = _
  rw [refinedEntry M (measurable_fst (measurableSet_singleton a)),Finset.sum_eq_single a]
  · have he : labelSlice a (Prod.fst ⁻¹' ({a} : Set (Diagram d n)) : Set (Record d n Y)) = univ := by
      ext y
      simp [labelSlice]
    rw [he,M.total,Matrix.mul_one]
    exact labelIdem _ _
  · intro u _ hu
    have he : labelSlice u (Prod.fst ⁻¹' ({a} : Set (Diagram d n)) : Set (Record d n Y)) = ∅ := by
      ext y
      simp [labelSlice,hu]
    rw [he,M.effect.empty,Matrix.mul_zero,Matrix.zero_mul]
  · simp

def planeState (J : Matrix (Fin d) (Fin b) ℂ) : CMatrix (Fin d) :=
  (b : ℝ)⁻¹ • (J * Jᴴ)

theorem planePositive (J : Matrix (Fin d) (Fin b) ℂ) : (planeState J).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose J).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem planeTrace {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) (hb : 0 < b) :
    (planeState J).trace = 1 := by
  rw [planeState,trace_smul,trace_mul_comm,hj,trace_one,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne')]

theorem planeRep (a : Diagram d n) (J : Matrix (Fin d) (Fin b) ℂ) :
    repAction a (planeState J) = ((b : ℂ)⁻¹)^n • repAction a (J * Jᴴ) := by
  have he : planeState J = (b : ℂ)⁻¹ • (J * Jᴴ) := by
    ext i j
    rw [planeState,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  rw [he,repHomogeneous]

theorem planeWeight (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    physicalWeight a (planeState J) =
      (multiplicity a : ℂ) * (sectorDim a b : ℂ) / (b : ℂ)^n := by
  rw [physicalWeight,planeRep,trace_smul,smul_eq_mul,sectorTrace a hj,inv_pow,div_eq_mul_inv]
  ring

theorem planeWeightIff (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ}
    (hj : Jᴴ * J = 1) (hb : 0 < b) :
    physicalWeight a (planeState J) ≠ 0 ↔ rowCount (heights a) ≤ b := by
  rw [planeWeight a hj,← sectorDimPositive]
  simp [(multiplicityPos a).ne',hb.ne',Nat.pos_iff_ne_zero]

theorem nestedIso {J : Matrix (Fin d) (Fin b) ℂ} {K : Matrix (Fin b) (Fin r) ℂ}
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) : (J * K)ᴴ * (J * K) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hj,Matrix.one_mul,hk]

theorem nestedWeight (M : GeneralPOVM Y (Word d n)) (a : Diagram d n)
    {J : Matrix (Fin d) (Fin b) ℂ} {K : Matrix (Fin b) (Fin r) ℂ}
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) :
    ((schurRefinement M).effect (Prod.fst ⁻¹' {a}) * tensorPowMatrix (planeState (J * K)) n).trace =
      (multiplicity a : ℂ) * (sectorDim a r : ℂ) / (r : ℂ)^n := by
  rw [refinedLabel,schurProjector,jointLabel,physicalLabelMass a (planePositive _).isHermitian,
    planeWeight a (nestedIso hj hk)]

theorem supportedDimension (a : Diagram d n) {J : Matrix (Fin d) (Fin r) ℂ}
    (hj : Jᴴ * J = 1) (hr : r ≤ b) (hp : repAction a (J * Jᴴ) ≠ 0) :
    0 < sectorDim a b :=
  (sectorDimPositive a b).mpr (((sectorSupported a hj).mp hp).trans hr)

end
end TrimmedKeyl487
