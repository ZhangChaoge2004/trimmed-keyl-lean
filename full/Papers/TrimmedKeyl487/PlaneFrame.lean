import Papers.TrimmedKeyl487.RowFraction
import Papers.TrimmedKeyl487.ProjectionPair

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} {P : CMatrix (Fin d)}

theorem planeHasFrame (hp : isPlane b P) :
    ∃ J : Matrix (Fin d) (Fin b) ℂ, Jᴴ * J = 1 ∧ P = J * Jᴴ := by
  let L := LinearMap.range P.mulVecLin
  let J := basisMatrix L
  have hj : Jᴴ * J = 1 := basisIso L
  have hl : J * Jᴴ * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec]
    exact basisResolves L ⟨_,rfl⟩
  have hk : P * J = J := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,mulVec_single_one]
    obtain ⟨v,hv⟩ := basisCol L j
    rw [mulVecLin_apply] at hv
    change P *ᵥ (basisMatrix L).col j = (basisMatrix L).col j
    rw [← hv,mulVec_mulVec,hp.2.1]
  have hq : P = J * Jᴴ := by
    have he := congrArg Matrix.conjTranspose hl
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.1.eq,
      ← Matrix.mul_assoc,hk] at he
    exact he.symm
  have hb : b = dimPart L := by
    have hh := hp.2.2
    rw [hq,(isoPlane hj).2.2] at hh
    exact_mod_cast hh.symm
  subst b
  exact ⟨J,hj,hq⟩

theorem planePSD (hp : isPlane b P) : P.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose P
  rwa [hp.1.eq,hp.2.1] at h

theorem isPlaneSectorTrace (a : Diagram d n) (hp : isPlane b P) :
    (repAction a P).trace = (sectorDim a b : ℂ) := by
  obtain ⟨J,hj,rfl⟩ := planeHasFrame hp
  exact sectorTrace a hj

end
end TrimmedKeyl487
