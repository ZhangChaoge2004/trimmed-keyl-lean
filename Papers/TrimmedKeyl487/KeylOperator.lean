import Papers.TrimmedKeyl487.KeylIntegral
import Papers.TrimmedKeyl487.ModelSpectrum
import Papers.TrimmedKeyl487.ModelPath

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} [NeZero d] (h : Fin k → Fin (d+1))

omit [NeZero d] in
theorem keylRowCount :
    (TKBounds.positiveRows (TKBounds.rowsOfColumns h)).card = rowCount h := rfl

theorem keylExponent {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t u c : ℝ) :
    (modelBasis h)ᴴ * exp (t • TKBounds.sectorGenerator h A +
      u • (TKBounds.sectorGenerator h (A*A) + c • 1)) * modelBasis h =
      exp (t • modelGen h A + u • (modelGen h (A*A) + c • 1)) := by
  apply expCompression _ _ (modelBasis h) (basisIso _)
  have hs : (A*A).IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_mul,ha.eq]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,genOnBasis h ha,genOnBasis h hs]

/-- 保留寄存器的算子指数矩。允许任意列高和任意 Hermitian 收缩算符。 -/
theorem keylOperatorMGF {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    let u := -t - Real.log (1-t)
    let c := (rowCount h : ℝ) * (A*A).trace.re
    (exp (t • modelGen h A + u • (modelGen h (A*A) + c • 1)) -
      keylMoment h (fun U => Real.exp (t * TKBounds.sectorRead h A U))).PosSemidef := by
  have hm := (TKBounds.cyclicSectorMGFPosSemidef h A ha hn t ht ht1).conjTranspose_mul_mul_same
    (modelBasis h)
  rw [Matrix.mul_sub,Matrix.sub_mul,keylExponent h ha,keylRowCount] at hm
  dsimp only
  rw [keylIntegral h (fun U => Real.exp (t * TKBounds.sectorRead h A U)) (Real.continuous_exp.comp
    (continuous_const.mul (TKBounds.sectorReadContinuous h A)))]
  exact hm

theorem retainedOperatorMGF (K r : ℕ) (hh : Antitone h) (ρ : CMatrix (Fin d))
    (hr : ρ.rank ≤ r) (m : ℕ) (hp : (m : ℂ) * (modelAction h ρ).trace ≠ 0)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) :
    let s := shortCols h K
    let u := -t - Real.log (1-t)
    let c := (rowCount s : ℝ) * (A*A).trace.re
    rowCount s ≤ min K r ∧
      (exp (t • modelGen s A + u • (modelGen s (A*A) + c • 1)) -
        keylMoment s (fun U => Real.exp (t * TKBounds.sectorRead s A U))).PosSemidef :=
  ⟨modelShortRows h hh ρ hr m hp K,keylOperatorMGF _ ha hn ht ht1⟩

end
end TrimmedKeyl487
