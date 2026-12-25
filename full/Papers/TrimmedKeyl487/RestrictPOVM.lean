import Papers.TrimmedKeyl487.PosteriorBudget
import Papers.TrimmedKeyl487.ClipQuery

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d m n r f : ℕ} {Y : Type} [MeasurableSpace Y]

theorem planeRank {J : Matrix (Fin m) (Fin r) ℂ} (hj : Jᴴ * J = 1) (hr : 0 < r) :
    (planeState J).rank = r := by
  have h : planeState J = (r : ℂ)⁻¹ • (J * Jᴴ) := by
    ext i j
    simp only [planeState,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_natCast,smul_eq_mul]
  have hh := Matrix.rank_conjTranspose_mul_self Jᴴ
  rw [conjTranspose_conjTranspose,rank_conjTranspose] at hh
  rw [h,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hr.ne'))),hh,
    ← rank_conjTranspose_mul_self J,hj,rank_one,Fintype.card_fin]

theorem paddedPlane (h : m ≤ d) {J : Matrix (Fin m) (Fin r) ℂ}
    (hj : Jᴴ * J = 1) (hr : 0 < r) :
    (zeroPad h (planeState J)).PosSemidef ∧ (zeroPad h (planeState J)).trace = 1 ∧
      (zeroPad h (planeState J)).rank = r :=
  ⟨zeroPadPositive h (planePositive J),(zeroPadTrace _ _).trans (planeTrace hj hr),
    (zeroPadRank _ _).trans (planeRank hj hr)⟩

def restrictLinear (W : Matrix (Word d n) (Word m n) ℂ) :
    CMatrix (Word d n) →ₗ[ℂ] CMatrix (Word m n) where
  toFun X := Wᴴ * X * W
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

variable (h : m ≤ d) (M : GeneralPOVM Y (Word d n))

def restrictPOVM : GeneralPOVM Y (Word m n) where
  effect := M.effect.mapRange (restrictLinear (wordMatrix n (frame h))).toAddMonoidHom
    (restrictLinear (wordMatrix n (frame h))).continuous_of_finiteDimensional
  positive S hs := (M.positive S hs).conjTranspose_mul_mul_same _
  total := by
    change (wordMatrix n (frame h))ᴴ * M.effect Set.univ * wordMatrix n (frame h) = 1
    rw [M.total,Matrix.mul_one,wordMatrixIso _ (frameIso h)]

theorem paddedCopies (ρ : CMatrix (Fin m)) (n : ℕ) :
    tensorPowMatrix (zeroPad h ρ) n =
      wordMatrix n (frame h) * tensorPowMatrix ρ n * (wordMatrix n (frame h))ᴴ := by
  rw [← wordMatrixSquare,zeroPad,wordMatrixMul,wordMatrixMul,wordMatrixStar,wordMatrixSquare]

theorem restrictBorn (ρ : CMatrix (Fin m)) (S : Set Y) :
    ((restrictPOVM h M).effect S * tensorPowMatrix ρ n).trace =
      (M.effect S * tensorPowMatrix (zeroPad h ρ) n).trace := by
  let W := wordMatrix n (frame h)
  change (Wᴴ * M.effect S * W * tensorPowMatrix ρ n).trace = _
  rw [paddedCopies,Matrix.mul_assoc Wᴴ,Matrix.mul_assoc Wᴴ,trace_mul_comm Wᴴ]
  simp only [W,Matrix.mul_assoc]

theorem restrictRefined (ρ : CMatrix (Fin m)) (hp : ρ.IsHermitian)
    (S : Set Y) (hs : MeasurableSet S) :
    ((schurRefinement (restrictPOVM h M)).effect (Prod.snd ⁻¹' S) * tensorPowMatrix ρ n).trace =
      (M.effect S * tensorPowMatrix (zeroPad h ρ) n).trace := by
  rw [refinedMarginal _ hp hs,restrictBorn]

theorem restrictBudget (hd : 2*f ≤ d) (hr : 0 < r) (hk : 2*r ≤ f) :
    letI : NeZero (2*f) := ⟨by omega⟩
    (∫ z, Real.log (∫ P, projectedDensity (restrictPOVM hd M) f r z P ^ 2
        ∂planeHaar (show f ≤ 2*f by omega)) ∂recordPrior (restrictPOVM hd M) r) ≤
      2 / (f : ℝ) * ((n : ℝ)*r + n*((n : ℝ)-1)/r) :=
  posteriorBudget (restrictPOVM hd M) hr hk

end
end TrimmedKeyl487
