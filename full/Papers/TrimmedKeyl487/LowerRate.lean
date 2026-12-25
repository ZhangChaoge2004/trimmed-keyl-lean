import Papers.TrimmedKeyl487.UpperBudget

open TKBounds
namespace TrimmedKeyl487

noncomputable def geometry (r F P : ℝ) : ℝ :=
  min (Real.sqrt (r*F*P)) ((F*P)^(2/3:ℝ))

theorem rateInPrecision {r F L ε : ℝ} (hr : 0 ≤ r) (hF : 0 ≤ F) (hL : 0 ≤ L) (he : 0 < ε) :
    rate r F L ε = L/ε^2 + geometry r F (L/ε^2) := by
  unfold rate geometry
  rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq he.le, ← mul_div_assoc]

private theorem satCube {B : ℝ} (h : 0 ≤ B) : (B^(2/3:ℝ))^3 = B^2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

/-- 精度占优时，两个几何分支中至少一个由精度项支付。 -/
theorem precisionDominates {P r F : ℝ} (hP : 0 ≤ P) (hr : 0 ≤ r) (hF : 0 ≤ F)
    (hlarge : F * min r F ≤ 10^12 * P) : geometry r F P ≤ 10^6 * P := by
  unfold geometry
  rcases le_total r F with h | h
  · rw [min_eq_left h] at hlarge
    apply (min_le_left _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hP]
  · rw [min_eq_right h] at hlarge
    apply (min_le_right _ _).trans
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [satCube (mul_nonneg hF hP)]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge (sq_nonneg P),
      mul_nonneg (sq_nonneg P) hP]

/-- 从 Schur 信息预算中取出有效秩，无须预设主导项。 -/
theorem rankFromInformation {u R n C : ℝ} (hu : 0 < u) (hR : 0 < R) (hRu : R ≤ u)
    (hn : 0 ≤ n) (hC : 1 ≤ C) (hinfo : u^3 ≤ C*(n*R+n^2/R)) :
    Real.sqrt (R*u^3) ≤ 2*C*n := by
  let z := Real.sqrt (R*u^3)
  have hz : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hz2 : z^2 = R*u^3 := Real.sq_sqrt (by positivity)
  have hr2 : R^2 ≤ z := by
    apply le_of_sq_le_sq _ hz.le
    rw [hz2]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRu 3) hR.le]
  change z ≤ 2*C*n
  by_cases hzN : z ≤ n
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2*C-1) hn]
  · have hsum : n*R^2+n^2 ≤ 2*n*z := by
      nlinarith only [mul_le_mul_of_nonneg_left hr2 hn,
        mul_le_mul_of_nonneg_left (le_of_not_ge hzN) hn]
    have hmul := mul_le_mul_of_nonneg_right hinfo hR.le
    have hc : (n*R+n^2/R)*R = n*R^2+n^2 := by field_simp
    have hh : z^2 ≤ C*(n*R^2+n^2) := by
      rw [← hc, hz2]
      linarith only [hmul]
    have hf := hh.trans (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ C))
    by_contra! h
    nlinarith only [mul_pos (sub_pos.mpr h) hz, hf]

theorem geometryAtRank {P r F f R u : ℝ} (hP : 0 < P) (hr : 0 ≤ r) (hF : 0 ≤ F)
    (hf : F ≤ 4*f) (hR : 0 < R) (hu : 0 < u)
    (hsize : u^3 = f*P) (hfloor : min r u ≤ 2*R) :
    geometry r F P ≤ 8*Real.sqrt (R*u^3) := by
  let z := Real.sqrt (R*u^3)
  have hz := Real.sq_sqrt (show 0 ≤ R*u^3 by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hB : F*P ≤ 4*u^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hf hP.le,hsize]
  unfold geometry
  rcases le_total r u with h | h
  · rw [min_eq_left h] at hfloor
    apply (min_le_left _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul hfloor hB (mul_nonneg hF hP.le) (by positivity : 0 ≤ 2*R),
      mul_nonneg hR.le (pow_nonneg hu.le 3), hz]
  · rw [min_eq_right h] at hfloor
    apply (min_le_right _ _).trans
    have hs : (F*P)^(2/3:ℝ) ≤ 4*u^2 := by
      apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) (by decide : 3 ≠ 0)).mp
      rw [satCube (mul_nonneg hF hP.le)]
      nlinarith only [mul_self_le_mul_self (mul_nonneg hF hP.le) hB, sq_nonneg (u^3)]
    apply hs.trans (le_of_sq_le_sq _ (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right hfloor (pow_nonneg hu.le 3),
      mul_nonneg hR.le (pow_nonneg hu.le 3), hz]

/-- K 为精度下界常数的倒数。小 L 分支需供应有效维数及信息不等式。 -/
theorem lowerFromPrecisionAndInformation {N : ℕ} {r F L ε K : ℝ}
    (hr : 1 ≤ r) (hF : 1 ≤ F) (hL : 0 < L) (he : 0 < ε)
    (hprecision : L/ε^2 ≤ K*N)
    (hmodel : L/ε^2 ≤ F*min r F / 10^12 →
      ∃ f R u : ℝ, F ≤ 4*f ∧ 0 < R ∧ 0 < u ∧ R ≤ u ∧ min r u ≤ 2*R ∧
        u^3 = f*(L/ε^2) ∧
        L/128 ≤ (2*(256*ε)^2/f)*((401*N)*R + (401*N)*(401*N-1)/R)) :
    rate r F L ε ≤ (K + max (10^6*K) (16*16777216*401))*N := by
  let P := L/ε^2
  have hP : 0 < P := div_pos hL (sq_pos_of_pos he)
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := by linarith
  have hF0 : 0 ≤ F := by linarith
  rw [rateInPrecision hr0 hF0 hL.le he]
  change P + geometry r F P ≤ _
  by_cases hsmall : P ≤ F*min r F / 10^12
  · obtain ⟨f,R,u,hf,hR,hu,hRu,hfloor,hu3,hi⟩ := hmodel hsmall
    have hf0 : 0 < f := by linarith
    have hcost : u^3 ≤ 16777216*((401*N)*R + (401*N)^2/R) := by
      have haux := mul_le_mul_of_nonneg_right hi hf0.le
      have hclean : (2*(256*ε)^2/f)*((401*N)*R+(401*N)*(401*N-1)/R)*f =
          (2*(256*ε)^2)*((401*N)*R+(401*N)*(401*N-1)/R) := by field_simp
      rw [hclean] at haux
      rw [hu3, ← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
      have hdiff : (401*(N:ℝ))*(401*N-1)/R ≤ (401*N)^2/R :=
        div_le_div_of_nonneg_right (by nlinarith only [hn]) hR.le
      nlinarith only [haux,mul_le_mul_of_nonneg_right hdiff (sq_nonneg ε)]
    have hroot := rankFromInformation hu hR hRu (show 0 ≤ 401*(N:ℝ) by positivity)
      (by norm_num : (1:ℝ) ≤ 16777216) hcost
    have hg := (geometryAtRank hP hr0 hF0 hf hR hu hu3 hfloor).trans
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 8))
    change P ≤ K*N at hprecision
    nlinarith only [hg,hprecision,mul_le_mul_of_nonneg_right
      (le_max_right (10^6*K) (16*16777216*401)) hn]
  · have hh := precisionDominates hP.le hr0 hF0 (show F*min r F ≤ 10^12*P by
      linarith only [le_of_not_ge hsmall])
    change P ≤ K*N at hprecision
    nlinarith only [hh,hprecision,mul_le_mul_of_nonneg_right
      (le_max_left (10^6*K) (16*16777216*401)) hn]

end TrimmedKeyl487
