import Papers.TrimmedKeyl487.NoiseLaw

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section

variable {m : ℕ}

def rayState (x : EuclideanSpace ℂ (Fin m)) : CMatrix (Fin m) :=
  vecMulVec x (star ⇑x)

def rayValue (A : CMatrix (Fin m)) (x : EuclideanSpace ℂ (Fin m)) : ℝ :=
  (⟪x, toEuclideanLin A x⟫).re

theorem rayStateProps {x : EuclideanSpace ℂ (Fin m)} (hx : ‖x‖ = 1) :
    (rayState x).PosSemidef ∧ (rayState x).trace = 1 ∧
      (rayState x)^2 = ((1:ℕ):ℝ)⁻¹ • rayState x := by
  have hd : star ⇑x ⬝ᵥ ⇑x = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
    simp
  refine ⟨posSemidef_vecMulVec_self_star _,?_,?_⟩
  · rw [rayState,trace_vecMulVec,dotProduct_comm,hd]
  · simp only [rayState,sq,vecMulVec_mul_vecMulVec,hd,one_smul,Nat.cast_one,inv_one]

theorem rayRead (A : CMatrix (Fin m)) (x : EuclideanSpace ℂ (Fin m)) :
    (rayState x * A).trace.re = rayValue A x := by
  rw [trace_mul_comm,rayState,mul_vecMulVec,trace_vecMulVec,rayValue,
    EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem rayTail (hm : 0 < m) {x : EuclideanSpace ℂ (Fin m)} (hx : ‖x‖ = 1) :
    (gueLaw m).real {A | 8 ≤ |rayValue A x|} ≤ 2 * Real.exp (-32*m) := by
  obtain ⟨hp,ht,hh⟩ := rayStateProps hx
  have hu := fixedNoiseTail hm (by decide : 0 < 1) hp ht hh (by norm_num : (0:ℝ) ≤ 8)
  simp only [rayRead,Nat.cast_one,mul_one] at hu
  refine hu.trans_eq ?_
  congr 2
  ring

theorem rayEntryBound (A : CMatrix (Fin m)) (x y : EuclideanSpace ℂ (Fin m)) :
    |(⟪x, toEuclideanLin A y⟫).re| ≤ ‖x‖ * (‖A‖ * ‖y‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec y) (norm_nonneg x)))

theorem rayClose (A : CMatrix (Fin m)) {x y : EuclideanSpace ℂ (Fin m)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : dist x y ≤ 1/4) :
    |rayValue A x| ≤ |rayValue A y| + ‖A‖ / 2 := by
  have he : rayValue A x = rayValue A y + ((⟪x-y, toEuclideanLin A x⟫).re +
      (⟪y, toEuclideanLin A (x-y)⟫).re) := by
    simp only [rayValue,inner_sub_left,map_sub,inner_sub_right,Complex.sub_re]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  refine (add_le_add (rayEntryBound A (x-y) x) (rayEntryBound A y (x-y))).trans ?_
  rw [hx,hy,← dist_eq_norm]
  nlinarith [norm_nonneg A]

theorem rayControls {A : CMatrix (Fin m)} (ha : A.IsHermitian) {b : ℝ} (hb : 0 ≤ b)
    {s : Finset (EuclideanSpace ℂ (Fin m))} (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hc : ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4)
    (hv : ∀ y ∈ s, |rayValue A y| ≤ b) : ‖A‖ ≤ 2*b := by
  have he (i : Fin m) : |ha.eigenvalues i| ≤ b + ‖A‖ / 2 := by
    let x := ha.eigenvectorBasis i
    have hx : ‖x‖ = 1 := ha.eigenvectorBasis.orthonormal.1 i
    obtain ⟨y,hy,hxy⟩ := hc x hx
    have hxe : ha.eigenvalues i = rayValue A x := by
      rw [ha.eigenvalues_eq,dotProduct_comm,rayValue,EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    rw [hxe]
    exact (rayClose A hx (hs y hy) hxy).trans (add_le_add (hv y hy) le_rfl)
  have hn : ‖A‖ ≤ b + ‖A‖ / 2 := by
    conv_lhs => rw [ha.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa [Function.comp_apply,Real.norm_eq_abs] using he i
  linarith

end
end TrimmedKeyl487
