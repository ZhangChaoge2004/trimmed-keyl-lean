import Papers.TrimmedKeyl487.QRFlagAction
import Papers.TrimmedKeyl487.KeylIntegral

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

def qrProjector (U : FlagUnitary d) := vecMulVec (unitFlag h U) (star (unitFlag h U))

theorem qrDensityProjector (U : FlagUnitary d) :
    keylDensity h U = (Fintype.card (ModelIndex h) : ℂ) • qrProjector h U := rfl

theorem qrProjectorOrbit (U : FlagUnitary d) :
    qrProjector h U = modelAction h U.val * qrProjector h 1 * (modelAction h U.val)ᴴ := by
  rw [qrProjector,qrProjector,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← star_mulVec,unitFlagAction]

theorem qrExponentialStar {B : CMatrix (Fin d)} (hb : B.IsHermitian) (s : ℝ) :
    (exp (s • modelGen h B))ᴴ = exp (s • modelGen h B) := by
  rw [← Matrix.star_eq_conjTranspose,star_exp,star_smul,star_trivial,Matrix.star_eq_conjTranspose,
    (modelGenStar h hb).eq]

end
end TrimmedKeyl487
