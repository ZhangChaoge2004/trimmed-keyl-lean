import Papers.TrimmedKeyl487.Frame

open QIT Matrix
open scoped Matrix.Norms.Operator RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

abbrev HermCoords (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin m)

def hermEntry (x : HermCoords m) (i j : Fin m) : ℂ :=
  if i = j then x (i,j)
  else if i < j then ⟨Real.sqrt 2 / 2 * x (i,j), Real.sqrt 2 / 2 * x (j,i)⟩
  else ⟨Real.sqrt 2 / 2 * x (j,i), -(Real.sqrt 2 / 2 * x (i,j))⟩

def hermOf : HermCoords m →ₗ[ℝ] CMatrix (Fin m) where
  toFun x := Matrix.of (hermEntry x)
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply,hermEntry,PiLp.add_apply]
    split_ifs <;> apply Complex.ext <;> simp <;> ring
  map_smul' c x := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,hermEntry,PiLp.smul_apply,
      RingHom.id_apply,smul_eq_mul,Complex.real_smul]
    split_ifs <;> apply Complex.ext <;> simp <;> ring

theorem hermOfApply (x : HermCoords m) (i j : Fin m) : hermOf x i j = hermEntry x i j := rfl

theorem hermOfStar (x : HermCoords m) : (hermOf x).IsHermitian := by
  rw [IsHermitian]
  ext i j
  all_goals
    simp only [conjTranspose_apply,hermOfApply,hermEntry]
    rcases lt_trichotomy i j with h|h|h
    · apply Complex.ext <;> simp [h,h.ne,h.ne',h.not_gt]
    · subst j; simp
    · apply Complex.ext <;> simp [h,h.ne,h.ne',h.not_gt]

def hermRead (A : CMatrix (Fin m)) : HermCoords m :=
  WithLp.toLp 2 (fun p =>
    if p.1 = p.2 then (A p.1 p.2).re
    else if p.1 < p.2 then Real.sqrt 2 * (A p.1 p.2).re
    else Real.sqrt 2 * (A p.2 p.1).im)

theorem hermReadOf (x : HermCoords m) : hermRead (hermOf x) = x := by
  have hs : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ext ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · simp [hermRead,hermOfApply,hermEntry,h,h.ne,← mul_assoc,hs]
  · subst j; simp [hermRead,hermOfApply,hermEntry]
  · simp [hermRead,hermOfApply,hermEntry,h,h.ne,h.ne',h.not_gt,← mul_assoc,hs]

theorem hermOfRead {A : CMatrix (Fin m)} (ha : A.IsHermitian) : hermOf (hermRead A) = A := by
  have hs : Real.sqrt 2 / 2 * Real.sqrt 2 = 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply Matrix.ext
  intro i j
  rw [hermOfApply,hermEntry]
  rcases lt_trichotomy i j with h|h|h
  · apply Complex.ext <;> simp [hermRead,h,h.ne,h.ne',h.not_gt,← mul_assoc,hs]
  · subst j
    simp only [ite_true,hermRead,WithLp.ofLp_toLp]
    exact Complex.conj_eq_iff_re.mp (ha.apply i i)
  · rw [← ha.apply i j]
    apply Complex.ext <;> simp [hermRead,h,h.ne,h.ne',h.not_gt,← mul_assoc,hs]

theorem hermPairEntry (x y : HermCoords m) (i j : Fin m) :
    (hermOf x i j * hermOf y j i).re =
      (x (i,j) * y (i,j) + x (j,i) * y (j,i)) / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [hermOfApply,hermEntry]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.ne',h.not_gt,Complex.mul_re]
    ring_nf
    rw [hs]
    ring
  · subst j; simp
  · simp [h,h.ne,h.ne',h.not_gt,Complex.mul_re]
    ring_nf
    rw [hs]
    ring

theorem hermPair (x y : HermCoords m) :
    (hermOf x * hermOf y).trace.re = ⟪x,y⟫ := by
  have he : ⟪x,y⟫ = ∑ i, ∑ j, x (i,j) * y (i,j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
    simp [mul_comm]
  rw [he,Matrix.trace]
  simp only [diag_apply,Matrix.mul_apply,Complex.re_sum,hermPairEntry,
    ← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin m => x (j,i) * y (j,i))]
  ring

theorem hermSquare (x : HermCoords m) : (hermOf x * hermOf x).trace.re = ‖x‖^2 := by
  rw [hermPair,real_inner_self_eq_norm_sq]

end
end TrimmedKeyl487
