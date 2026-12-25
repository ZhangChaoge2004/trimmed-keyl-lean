import Papers.TrimmedKeyl487.DonationTrace

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem rotateWitness (U V W : FlagUnitary d) :
    ‖U.valᴴ * W.val * U.val - V.valᴴ * W.val * V.val‖ ≤ 2 * ‖U.val - V.val‖ := by
  have he : U.valᴴ * W.val * U.val - V.valᴴ * W.val * V.val =
      (U.val-V.val)ᴴ * W.val * U.val + V.valᴴ * W.val * (U.val-V.val) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  have hv : V.valᴴ = (star V).val := rfl
  rw [hv,Matrix.mul_assoc (star V).val,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_conjTranspose,two_mul]

theorem orbitWitness (U W : FlagUnitary d) :
    (orbitOutput h U * W.val).trace =
      (diagonal (TKBounds.donationCoefficient h) * (U.valᴴ * W.val * U.val)).trace := by
  rw [orbitOutput,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U.val,Matrix.mul_assoc]

theorem roundOrbit (U V W : FlagUnitary d) :
    ‖((orbitOutput h U - orbitOutput h V) * W.val).trace‖ ≤
      donationMass h * (2 * ‖U.val - V.val‖) := by
  rw [Matrix.sub_mul,trace_sub,orbitWitness,orbitWitness,← trace_sub,← Matrix.mul_sub]
  exact (donationTrace h _).trans
    (mul_le_mul_of_nonneg_left (rotateWitness U V W) (by unfold donationMass; positivity))

end
end TrimmedKeyl487
