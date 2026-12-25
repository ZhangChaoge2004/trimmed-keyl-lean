import Papers.TrimmedKeyl487.RealQuarterNet
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

theorem realEntryBound (A : Matrix (Fin m) (Fin s) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin s)) :
    |⟪u, toEuclideanLin A w⟫| ≤ ‖u‖ * (‖A‖ * ‖w‖) :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec w) (norm_nonneg u))

theorem realEntryClose (A : Matrix (Fin m) (Fin s) ℝ)
    {u v : EuclideanSpace ℝ (Fin m)} {w z : EuclideanSpace ℝ (Fin s)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : dist u v ≤ 1/4) (hwz : dist w z ≤ 1/4) :
    |⟪u, toEuclideanLin A w⟫| ≤ |⟪v, toEuclideanLin A z⟫| + ‖A‖ / 2 := by
  have he : ⟪u, toEuclideanLin A w⟫ = ⟪v, toEuclideanLin A z⟫ +
      (⟪u-v, toEuclideanLin A w⟫ + ⟪v, toEuclideanLin A (w-z)⟫) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  refine (add_le_add (realEntryBound A (u-v) w) (realEntryBound A v (w-z))).trans ?_
  rw [hv,hw,← dist_eq_norm,← dist_eq_norm]
  nlinarith [norm_nonneg A]

theorem realNetControls (A : Matrix (Fin m) (Fin s) ℝ) {b : ℝ} (hb : 0 ≤ b)
    {U : Finset (EuclideanSpace ℝ (Fin m))} {W : Finset (EuclideanSpace ℝ (Fin s))}
    (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hc : ∀ u, ‖u‖ = 1 → ∃ v ∈ U, dist u v ≤ 1/4)
    (hd : ∀ w, ‖w‖ = 1 → ∃ z ∈ W, dist w z ≤ 1/4)
    (he : ∀ v ∈ U, ∀ z ∈ W, |⟪v, toEuclideanLin A z⟫| ≤ b) : ‖A‖ ≤ 2*b := by
  have ht : ‖A‖ ≤ b + ‖A‖/2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) ?_
    intro w u hw hu
    change ⟪toEuclideanLin A w, u⟫ ≤ b + ‖A‖/2
    rw [real_inner_comm]
    obtain ⟨v,hv,huv⟩ := hc u hu
    obtain ⟨z,hz,hwz⟩ := hd w hw
    exact (le_abs_self _).trans ((realEntryClose A (hU v hv) hw huv hwz).trans
      (add_le_add (he v hv z hz) le_rfl))
  linarith

end
end TrimmedKeyl487
