import Papers.TrimmedKeyl487.FlowBasis
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Interval.Finset.Fin

section
open scoped Matrix BigOperators
namespace TKBounds

/-- 两个等长行恰被相同的一组列覆盖。 -/
theorem sameRowsSameColumns {d n : ℕ} (height : Fin n → Fin (d+1)) (a b : Fin d)
    (hab : rowsOfColumns height a = rowsOfColumns height b) (c : Fin n) :
    a.val < (height c).val ↔ b.val < (height c).val := by
  classical
  let s := fun i : Fin d => Finset.univ.filter (fun j : Fin n => i.val < (height j).val)
  have hcard : (s a).card = (s b).card := hab
  have hsub {i j : Fin d} (h : i ≤ j) : s j ⊆ s i := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (show i.val ≤ j.val from h) (Finset.mem_filter.mp hk).2⟩
  have he : s a = s b := by
    rcases le_total a b with h|h
    · exact (Finset.eq_of_subset_of_card_le (hsub h) hcard.le).symm
    · exact Finset.eq_of_subset_of_card_le (hsub h) hcard.ge
  have hm : c ∈ s a ↔ c ∈ s b := he ▸ Iff.rfl
  simpa [s] using hm

noncomputable def permFlagMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Mat d :=
  (1 : Mat d).submatrix id σ

private theorem permFlagMul {d : ℕ} (U : Mat d) (σ : Equiv.Perm (Fin d)) :
    U * permFlagMat σ = U.submatrix id σ := by
  ext i j
  simp [permFlagMat, Matrix.mul_apply, Matrix.one_apply]

private theorem permFlagStar {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    star (permFlagMat σ) = permFlagMat σ.symm := by
  ext i j
  change star ((1 : Mat d) j (σ i)) = (1 : Mat d) i (σ.symm j)
  by_cases h : j = σ i
  · subst j
    rw [σ.symm_apply_apply i]
    simp
  · have hn : i ≠ σ.symm j := fun hij => h (by rw [hij,σ.apply_symm_apply])
    simp [h,hn]

noncomputable def permFlagUnitary {d : ℕ} (σ : Equiv.Perm (Fin d)) : FlagUnitary d :=
  ⟨permFlagMat σ, by
    rw [Unitary.mem_iff,permFlagStar,permFlagMul,permFlagMul]
    constructor
    · ext i j
      change (1 : Mat d) i (σ.symm (σ j)) = (1 : Mat d) i j
      rw [σ.symm_apply_apply j]
    · ext i j
      change (1 : Mat d) i (σ (σ.symm j)) = (1 : Mat d) i j
      rw [σ.apply_symm_apply j]⟩

private theorem prefixPermutation {d h : ℕ} (hd : h ≤ d) (σ : Equiv.Perm (Fin d))
    (stable : ∀ i : Fin d, (σ i).val < h ↔ i.val < h) :
    ∃ π : Equiv.Perm (Fin h), ∀ j, σ (Fin.castLE hd j) = Fin.castLE hd (π j) := by
  let f := fun j : Fin h => (⟨(σ (Fin.castLE hd j)).val,
    (stable _).mpr j.isLt⟩ : Fin h)
  have inj : Function.Injective f := by
    intro i j hij
    apply Fin.castLE_injective hd
    apply σ.injective
    exact Fin.ext (congrArg (fun x : Fin h => x.val) hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => Fin.ext rfl⟩

/-- 等行置换在所有旗标坐标上只引入同一个实符号。权零的行和空图也在内。 -/
theorem flagPermutationCharacter {d n : ℕ} (height : Fin n → Fin (d+1))
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ i, rowsOfColumns height (σ i) = rowsOfColumns height i) :
    ∃ χ : ℂ, χ * star χ = 1 ∧ ∀ (U : Mat d) (I : FlagIndices height),
      flagAmplitude height (U * permFlagMat σ) I = χ * flagAmplitude height U I := by
  classical
  have hp (c : Fin n) := prefixPermutation (Nat.le_of_lt_succ (height c).isLt) σ
    (fun i => sameRowsSameColumns height (σ i) i (hσ i) c)
  choose π hπ using hp
  let s := fun b : Fin n => (((Equiv.Perm.sign (π b) : ℤˣ) : ℤ) : ℂ)
  have hs (b : Fin n) : s b * star (s b) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π b)) with he|he <;> simp [s,he]
  refine ⟨∏ b, s b, ?_, ?_⟩
  · rw [star_prod, ← Finset.prod_mul_distrib]
    change (∏ b, s b * star (s b)) = 1
    simp only [hs, Finset.prod_const_one]
  · intro U I
    unfold flagAmplitude
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    let e := Fin.castLE (Nat.le_of_lt_succ (height b).isLt)
    let A := U.submatrix (I b) e
    have he : (U*permFlagMat σ).submatrix (I b) e = A.submatrix id (π b) := by
      rw [permFlagMul]
      ext i j
      change U (I b i) (σ (e j)) = U (I b i) (e (π b j))
      rw [show σ (e j) = e (π b j) from hπ b j]
    change ((U*permFlagMat σ).submatrix (I b) e).det = s b * A.det
    rw [he,Matrix.det_permute']


/-- 任意等行置换均保持真旗标秩一矩阵元。 -/
theorem equalRowProjectorInvariant {d n : ℕ} (height : Fin n → Fin (d+1))
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ i, rowsOfColumns height (σ i) = rowsOfColumns height i)
    (U : Mat d) (I J : FlagIndices height) :
    flagOuterEntry height (U*permFlagMat σ) I J = flagOuterEntry height U I J := by
  obtain ⟨χ,hχ,hw⟩ := flagPermutationCharacter height σ hσ
  simp only [flagOuterEntry,hw,star_mul]
  calc
    _ = (χ*star χ) * (flagAmplitude height U I * star (flagAmplitude height U J)) := by ring
    _ = _ := by rw [hχ,one_mul]

/-- 同时置换旗标的列只重标旋转后的可观测量的行与列。 -/
theorem permFlagConjugate {d : ℕ} (B U : Mat d) (σ : Equiv.Perm (Fin d)) :
    star (U*permFlagMat σ)*B*(U*permFlagMat σ) =
      (star U*B*U).submatrix σ σ := by
  let A := star U*B*U
  have hleft : star (permFlagMat σ)*A = A.submatrix σ id := by
    change (permFlagMat σ)ᴴ * A = _
    have h := congrArg Matrix.conjTranspose (permFlagMul Aᴴ σ)
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_submatrix] using h
  calc
    _ = (star (permFlagMat σ)*A)*permFlagMat σ := by simp [A,star_mul,mul_assoc]
    _ = _ := by rw [hleft,permFlagMul]; rfl


end TKBounds
end

section
open scoped Matrix
namespace TKBounds

/-- 正实对角 QR 线性化的唯一解。R 是上三角因子的导数。 -/
theorem qrTangentUnique {d} {H X R : Mat d} (hH : Herm H) (hadd : H = X + R)
    (hskew : ∀ i j, X j i = -star (X i j))
    (htri : ∀ i j, j < i → R i j = 0) (hdiag : ∀ i, (R i i).im = 0) :
    X = qrTangent H := by
  have he (i j : Fin d) : H i j = X i j + R i j := congrFun (congrFun hadd i) j
  have below (i j : Fin d) (h : j < i) : X i j = H i j := by
    rw [he, htri _ _ h, add_zero]
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [qrTangent,h,not_lt_of_ge h.le]
    rw [hskew j i, below j i h, ← hH j i]
  · subst j
    simp only [qrTangent, lt_irrefl, ↓reduceIte]
    apply Complex.ext
    · have hr := congrArg Complex.re (hskew i i)
      simp at hr
      change (X i i).re = 0
      linarith
    · have hh := congrArg Complex.im (hH i i)
      have hx := congrArg Complex.im (he i i)
      simp at hh
      simp only [Complex.add_im, hdiag i, add_zero] at hx
      change (X i i).im = 0
      linarith
  · simpa [qrTangent,h] using below i j h

/-- 实、虚右乘方向。两条对散度的贡献同号。 -/
theorem qrDivergencePair {d} (H : Mat d) (i j : Fin d) (h : i < j) :
    let Y := Matrix.single j i (1:ℂ) - Matrix.single i j (1:ℂ)
    let Z := Matrix.single j i Complex.I + Matrix.single i j Complex.I
    ((H*Y-Y*H) j i).re = (H j j).re - (H i i).re ∧
    ((H*Z-Z*H) j i).im = (H j j).re - (H i i).re := by
  dsimp only
  simp [mul_sub, sub_mul, mul_add, add_mul, h.ne, h.ne', Complex.mul_im]

/-- 每个列向量上的实二次型非正；在 Hermitian 域上给出 Löwner 符号。 -/
def QuadNonpos {d} (A : Mat d) : Prop :=
  ∀ x : Matrix (Fin d) (Fin 1) ℂ, ((xᴴ * A * x) 0 0).re ≤ 0

/-- 指数共轭的乘积法则右端。G 是吸收标量修正后的 Hermitian 半生成元。 -/
theorem integratingFactorSign {d} (G C Cdot L Ldot : Mat d) (hG : Gᴴ = G)
    (hC : Cdot = -(G*C)) (hflow : QuadNonpos (Ldot-G*L-L*G)) :
    QuadNonpos (Cdotᴴ*L*C + Cᴴ*Ldot*C + Cᴴ*L*Cdot) := by
  have hfac : Cdotᴴ*L*C + Cᴴ*Ldot*C + Cᴴ*L*Cdot = Cᴴ*(Ldot-G*L-L*G)*C := by
    rw [hC]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hG, mul_sub, sub_mul,
      neg_mul, mul_neg, Matrix.mul_assoc]
    abel
  rw [hfac]
  intro x
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hflow (C*x)

/-- 标量代价，含 t=0 与 t=1/2。 -/
theorem logCostQuadratic {t : ℝ} (h0 : 0 ≤ t) (hh : t ≤ 1/2) :
    0 ≤ -t - Real.log (1-t) ∧ -t - Real.log (1-t) ≤ t^2 := by
  have hpos : 0 < 1-t := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  refine ⟨by linarith,?_⟩
  have h2 : t^2 ≤ 1/4 := by nlinarith [mul_self_le_mul_self h0 hh]
  have h3 : t^3 ≤ 1/8 := by nlinarith [mul_le_mul h2 hh h0 (by norm_num)]
  have hpoly : 1 ≤ (1-t)*(1+(t+t^2)+(t+t^2)^2/2) := by
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t-t^2-t^3 by linarith)]
  have he := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg
    (add_nonneg h0 (sq_nonneg t))) hpos.le
  have hi : (1-t)⁻¹ ≤ Real.exp (t+t^2) := by
    rw [← one_div, div_le_iff₀ hpos, mul_comm]
    exact hpoly.trans he
  have hl := (Real.log_le_iff_le_exp (inv_pos.mpr hpos)).mpr hi
  rw [Real.log_inv] at hl
  linarith

end TKBounds
end

section
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance projectorRealAlgebra {d : ℕ} : NormedAlgebra ℝ (Mat d) :=
  .restrictScalars ℝ ℂ (Mat d)

/-- 矩阵元视为真实连续的实线性映射，供行列式和坐标光滑性使用。 -/
noncomputable def flagEntryCLM {d : ℕ} (i j : Fin d) : Mat d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem flagAmplitudeSmooth {d n : ℕ} (height : Fin n → Fin (d+1)) (I : FlagIndices height) :
    ContDiff ℝ 1 (fun U : Mat d => flagAmplitude height U I) := by
  classical
  unfold flagAmplitude columnMinor
  simp_rw [Matrix.det_apply', Matrix.submatrix_apply]
  apply contDiff_prod
  intro b _
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact (flagEntryCLM _ _).contDiff

theorem flagOuterSmooth {d n : ℕ} (height : Fin n → Fin (d+1)) (I J : FlagIndices height) :
    ContDiff ℝ 1 (fun U : Mat d => flagOuterEntry height U I J) :=
  (flagAmplitudeSmooth height I).mul (Complex.conjCLE.contDiff.comp (flagAmplitudeSmooth height J))

private theorem upperRightDifferential {d n : ℕ} (height : Fin n → Fin (d+1)) (U R : Mat d)
    (I J : FlagIndices height) (ht : R.IsUpperTriangular) (b : Fin d → ℝ)
    (hb : ∀ i, R i i = (b i : ℂ)) :
    fderiv ℝ (fun W => flagOuterEntry height W I J) U (U*R) =
      2*(∑ i, (rowsOfColumns height i : ℂ)*(b i : ℂ)) * flagOuterEntry height U I J := by
  let L := fun t : ℝ => (1 : Mat d) + t • R
  have htri (t : ℝ) : (L t).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := (show j < i from hij).ne'
    simp [L, hne, @ht i j hij]
  have h0 : L 0 = 1 := by simp [L]
  have hline : HasDerivAt L R 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    change HasDerivAt (fun t : ℝ => (1 : Mat d) i j + t • R i j) (R i j) 0
    rw [hasDerivAt_const_add_iff]
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (R i j)
  have hdiag (i : Fin d) : HasDerivAt (fun t => L t i i) (b i : ℂ) 0 := by
    rw [← hb]
    exact HasFDerivAt.comp_hasDerivAt 0 (flagEntryCLM i i).hasFDerivAt hline
  let p := fun W : Mat d => flagOuterEntry height W I J
  have h1 := triangularProjectorDerivative height (fun _ => U) L I J 0 b htri h0 hdiag
    (hasDerivAt_const (0:ℝ) (p U))
  have hp := ((flagOuterSmooth height I J).differentiable (by norm_num)).differentiableAt (x := U)
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hp.hasFDerivAt (hline.const_mul U)
    (by simp [h0] : U = U * L 0)
  simpa only [zero_add] using h2.unique h1

/-- 切向分解。对具体外幂的每个秩一矩阵元，两个环境方向的导数之差显式给出。 -/
theorem flagProjectorQR {d n : ℕ} (height : Fin n → Fin (d+1)) (U H : Mat d)
    (hH : Herm H) (I J : FlagIndices height) :
    let D := fderiv ℝ (fun W => flagOuterEntry height W I J) U
    D (U*H) = D (U*qrTangent H) +
      2*(∑ i, (rowsOfColumns height i : ℂ)*((H i i).re : ℂ))*flagOuterEntry height U I J := by
  let R := H-qrTangent H
  have ht : R.IsUpperTriangular := by
    intro i j hij
    simp [R, qrTangent, show j < i from hij]
  have hb (i : Fin d) : R i i = ((H i i).re : ℂ) := by
    have he := congrArg Complex.im (hH i i)
    simp at he
    apply Complex.ext
    · simp [R,qrTangent]
    · simp [R,qrTangent]
      linarith
  have hsum : U*H = U*qrTangent H + U*R := by
    rw [← mul_add, show qrTangent H+R=H by dsimp [R]; abel]
  dsimp only
  rw [hsum,map_add,upperRightDifferential height U R I J ht _ hb]

end TKBounds
end

section
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable def planeReal {d : ℕ} (i j : Fin d) : Mat d :=
  Matrix.single j i (1:ℂ) - Matrix.single i j (1:ℂ)
noncomputable def planeImag {d : ℕ} (i j : Fin d) : Mat d :=
  Matrix.single j i Complex.I + Matrix.single i j Complex.I

private theorem planeReal_skew {d : ℕ} (i j : Fin d) : star (planeReal i j) = -planeReal i j := by
  change (planeReal i j)ᴴ = _
  simp only [planeReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_single, star_one, neg_sub]

private theorem planeImag_skew {d : ℕ} (i j : Fin d) : star (planeImag i j) = -planeImag i j := by
  change (planeImag i j)ᴴ = _
  simp [planeImag, Matrix.single_neg, add_comm]

noncomputable def flagConjugate {d : ℕ} (B X : Mat d) : Mat d := star X * B * X

private theorem conjSmooth {d : ℕ} (B : Mat d) : ContDiff ℝ 1 (flagConjugate B) :=
  (((starL' ℝ : Mat d ≃L[ℝ] Mat d).contDiff).mul contDiff_const).mul contDiff_id

theorem conjugateTestingDerivative {d : ℕ} (B Y : Mat d) (hY : star Y = -Y)
    (z : FlagUnitary d) (p : Mat d →L[ℝ] ℂ) :
    rightFlagDerivative (fun X => p (flagConjugate B X)) Y z =
      p (flagConjugate B z * Y - Y * flagConjugate B z) := by
  let path := fun t => ((z * flagRotation Y hY t : FlagUnitary d) : Mat d)
  have h0 : path 0 = z.val := by simp [path,flagRotation]
  have hline : HasDerivAt path (z.val*Y) 0 := by
    have h : HasDerivAt path (path 0 * Y) 0 := rightRotationDerivative Y hY z 0
    rwa [h0] at h
  have hs : HasDerivAt (fun t => star (path t)) (star (z.val * Y)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (starL' ℝ : Mat d ≃L[ℝ] Mat d).toContinuousLinearMap.hasFDerivAt hline
  have hraw := (hs.mul_const B).mul hline
  have hpush := HasFDerivAt.comp_hasDerivAt 0 p.hasFDerivAt hraw
  have hf := (p.contDiff.comp (conjSmooth B)).differentiable (by norm_num)
  have hdiff := HasFDerivAt.comp_hasDerivAt_of_eq 0 (hf.differentiableAt (x:=z.val)).hasFDerivAt hline h0.symm
  have he := hdiff.unique hpush
  simpa only [rightFlagDerivative,Function.comp_def,h0,star_mul,hY,neg_mul,mul_assoc,
    flagConjugate,sub_eq_add_neg,add_comm] using he

noncomputable def realCoefficient {d : ℕ} (B : Mat d) (i j : Fin d) (U : Mat d) : ℂ :=
  ((flagConjugate B U j i).re : ℂ)
noncomputable def imagCoefficient {d : ℕ} (B : Mat d) (i j : Fin d) (U : Mat d) : ℂ :=
  ((flagConjugate B U j i).im : ℂ)

private noncomputable def reEntry {d : ℕ} (i j : Fin d) : Mat d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (flagEntryCLM j i))
private noncomputable def imEntry {d : ℕ} (i j : Fin d) : Mat d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (flagEntryCLM j i))

/-- 两个坐标方向在实际酉群右乘路径上的散度，各给同一对角差。 -/
theorem unitaryDivergencePair {d : ℕ} (B : Mat d) (z : FlagUnitary d) (i j : Fin d) (h : i < j) :
    let v := ((flagConjugate B z j j).re - (flagConjugate B z i i).re : ℝ)
    rightFlagDerivative (realCoefficient B i j) (planeReal i j) z = (v : ℂ) ∧
      rightFlagDerivative (imagCoefficient B i j) (planeImag i j) z = (v : ℂ) := by
  obtain ⟨hr,hi⟩ := qrDivergencePair (flagConjugate B z) i j h
  constructor
  · exact (conjugateTestingDerivative B _ (planeReal_skew i j) z (reEntry i j)).trans
      (congrArg Complex.ofReal hr)
  · exact (conjugateTestingDerivative B _ (planeImag_skew i j) z (imEntry i j)).trans
      (congrArg Complex.ofReal hi)

/-- 对实际 Haar 概率和任意 C¹ 测试函数，单对方向给出的积分关系。 -/
theorem unitaryPairIntegration {d : ℕ} [NeZero d] (B : Mat d) (i j : Fin d) (h : i<j)
    (u : Mat d → ℂ) (hu : ContDiff ℝ 1 u) :
    let diff := fun z : FlagUnitary d => (((flagConjugate B z j j).re - (flagConjugate B z i i).re : ℝ) : ℂ)
    (∫ z : FlagUnitary d, diff z * u z + realCoefficient B i j z * rightFlagDerivative u (planeReal i j) z ∂flagHaar d) = 0 ∧
    (∫ z : FlagUnitary d, diff z * u z + imagCoefficient B i j z * rightFlagDerivative u (planeImag i j) z ∂flagHaar d) = 0 := by
  constructor
  · simpa only [fun z => (unitaryDivergencePair B z i j h).1] using
      unitaryHaarProductRule (planeReal i j) (planeReal_skew i j) (realCoefficient B i j) u
        ((reEntry i j).contDiff.comp (conjSmooth B)) hu
  · simpa only [fun z => (unitaryDivergencePair B z i j h).2] using
      unitaryHaarProductRule (planeImag i j) (planeImag_skew i j) (imagCoefficient B i j) u
        ((imEntry i j).contDiff.comp (conjSmooth B)) hu

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

private noncomputable def rowDet (h : ℕ) : ContinuousMultilinearMap ℂ
    (fun _ : Fin h => Fin h → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

private theorem determinantRowDerivative {h : ℕ} (W : ℝ → Fin h → Fin h → ℂ)
    (Z : Fin h → Fin h → ℂ) (hW : ∀ i j, HasDerivAt (fun t => W t i j) (Z i j) 0) :
    HasDerivAt (fun t => Matrix.det (W t))
      (∑ i, Matrix.det (Function.update (W 0) i (Z i))) 0 := by
  classical
  let D := (rowDet h).restrictScalars ℝ
  have hdiff : HasDerivAt W Z 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hW i j
  have h := HasFDerivAt.comp_hasDerivAt 0 (D.hasFDerivAt (x:=W 0)) hdiff
  rw [ContinuousMultilinearMap.linearDeriv_apply] at h
  exact h

/-- 若环境矩阵的左切向是 B U，则一列的导数由该列每个张量槽上的 B 作用相加。 -/
theorem columnGeneratorDerivative {d h : ℕ} (hd : h ≤ d) (I : Fin h → Fin d)
    (U : ℝ → Mat d) (B : Mat d)
    (hU : ∀ i j, HasDerivAt (fun t => U t i j) ((B * U 0) i j) 0) :
    HasDerivAt (fun t => columnMinor hd (U t) I)
      (∑ j, ∑ k, B (I j) k * columnMinor hd (U 0) (Function.update I j k)) 0 := by
  classical
  let e := Fin.castLE hd
  let W := fun (t:ℝ) (i j : Fin h) => U t (I i) (e j)
  let Z := fun i j => (B * U 0) (I i) (e j)
  have ht := determinantRowDerivative W Z (fun i j => hU _ _)
  change HasDerivAt (fun t => Matrix.det (W t)) _ 0
  convert ht using 1
  symm
  apply Finset.sum_congr rfl
  intro j _
  let row := fun (k : Fin d) (l : Fin h) => U 0 k (e l)
  let L := Matrix.detRowAlternating.toMultilinearMap.toLinearMap (W 0) j
  have hz : Z j = ∑ k, B (I j) k • row k := by
    funext l
    simp [Z,Matrix.mul_apply,row,Finset.sum_apply,smul_eq_mul]
  change L (Z j) = _
  rw [hz,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul]
  congr 1
  change Matrix.det (Function.update (W 0) j (row k)) = _
  unfold columnMinor
  congr 1
  funext i l
  by_cases hi : i=j
  · subst i
    simp [row,e]
  · simp [Function.update_of_ne hi,W,e]

noncomputable def tensorGenerator {d n : ℕ} (height : Fin n → Fin (d+1)) (B : Mat d)
    (v : FlagIndices height → ℂ) (I : FlagIndices height) : ℂ :=
  ∑ b, ∑ j, ∑ k, B (I b j) k * v (Function.update I b (Function.update (I b) j k))

private theorem replaceColumn {d n : ℕ} (height : Fin n → Fin (d+1)) (U : Mat d)
    (I : FlagIndices height) (b : Fin n) (J : Fin (height b).val → Fin d) :
    flagAmplitude height U (Function.update I b J) =
       columnMinor (Nat.le_of_lt_succ (height b).isLt) U J *
         ∏ c ∈ Finset.univ.erase b, columnMinor (Nat.le_of_lt_succ (height c).isLt) U (I c) := by
  classical
  let p := fun c => columnMinor (Nat.le_of_lt_succ (height c).isLt) U (I c)
  let q := columnMinor (Nat.le_of_lt_succ (height b).isLt) U J
  have he : (fun c => columnMinor (Nat.le_of_lt_succ (height c).isLt) U ((Function.update I b J) c)) =
      Function.update p b q := by
    funext c
    by_cases hc : c = b
    · subst c
      simp [q]
    · simp [Function.update_of_ne hc,p]
  unfold flagAmplitude
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ b)]
  simp only [Finset.sdiff_singleton_eq_erase, p, q]

/-- 任意列高和任意 B，在完整张量坐标上得到实际的逐槽生成元。 -/
theorem flagTensorDerivative {d n : ℕ} (height : Fin n → Fin (d+1)) (U : ℝ → Mat d)
    (B : Mat d) (I : FlagIndices height)
    (hU : ∀ i j, HasDerivAt (fun t => U t i j) ((B*U 0) i j) 0) :
    HasDerivAt (fun t => flagAmplitude height (U t) I)
      (tensorGenerator height B (flagAmplitude height (U 0)) I) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u:=Finset.univ)
    (fun b _ => columnGeneratorDerivative (Nat.le_of_lt_succ (height b).isLt) (I b) U B hU)
  unfold flagAmplitude tensorGenerator
  convert h using 1
  apply Finset.sum_congr rfl
  intro b _
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change B _ _ * flagAmplitude height _ _ = _
  rw [replaceColumn]
  ring

end TKBounds
end

section
open scoped Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance highestRealAlgebra {d : ℕ} : NormedAlgebra ℝ (Mat d) :=
  .restrictScalars ℝ ℂ (Mat d)

private theorem conjugateHasDerivative {v : ℝ → ℂ} {v' : ℂ} (h : HasDerivAt v v' 0) :
    HasDerivAt (fun t => star (v t)) (star v') 0 :=
  HasFDerivAt.comp_hasDerivAt 0 Complex.conjCLE.toContinuousLinearMap.hasFDerivAt h

/-- 左乘的真实矩阵指数在旗标张量上给出逐槽生成元，在外积上给出两边之和。 -/
theorem flagOuterLeftGenerator {d n : ℕ} (height : Fin n → Fin (d+1))
    (U B : Mat d) (I J : FlagIndices height) :
    let v := flagAmplitude height U
    fderiv ℝ (fun W => flagOuterEntry height W I J) U (B*U) =
      tensorGenerator height B v I * star (v J) + v I * star (tensorGenerator height B v J) := by
  let p := fun W : Mat d => flagOuterEntry height W I J
  let line := fun t : ℝ => NormedSpace.exp (t • B) * U
  have h0 : line 0 = U := by simp [line]
  have hline : HasDerivAt line (B*U) 0 := by
    simpa only [line, zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const B (0:ℝ)).mul_const U
  have hcell (i j : Fin d) :
      HasDerivAt (fun t => line t i j) ((B*line 0) i j) 0 := by
    rw [h0]
    exact HasFDerivAt.comp_hasDerivAt 0 (flagEntryCLM i j).hasFDerivAt hline
  have hI := flagTensorDerivative height line B I hcell
  have hJ := flagTensorDerivative height line B J hcell
  have hP := hI.mul (conjugateHasDerivative hJ)
  have hp := (flagOuterSmooth height I J).differentiable (by norm_num)
  have hleft := HasFDerivAt.comp_hasDerivAt_of_eq 0 (hp.differentiableAt (x:=U)).hasFDerivAt hline h0.symm
  simpa only [h0] using hleft.unique hP

/-- 对真实酉矩阵、Hermitian B 以及任意列高，最高权投影的逐矩阵元 QR 恒等式。 -/
theorem physicalFlagProjectorQR {d n : ℕ} (height : Fin n → Fin (d+1))
    (U : FlagUnitary d) (B : Mat d) (hB : star B = B) (I J : FlagIndices height) :
    let H := flagConjugate B U
    let v := flagAmplitude height (U:Mat d)
    tensorGenerator height B v I * star (v J) + v I * star (tensorGenerator height B v J) =
      rightFlagDerivative (fun W => flagOuterEntry height W I J) (qrTangent H) U +
        2*(∑ i, (rowsOfColumns height i : ℂ)*(H i i).re)*flagOuterEntry height U I J := by
  let H := flagConjugate B U
  have hs : star H = H := by simp [H,flagConjugate,star_mul,hB,mul_assoc]
  have hh : Herm H := by
    intro i j
    exact (congrFun (congrFun hs j) i).symm
  have he : (U:Mat d)*H = B*U := by
    dsimp [H,flagConjugate]
    have hunit : (U : Mat d) * star (U : Mat d) = 1 := (Unitary.mem_iff.mp U.property).2
    rw [← mul_assoc, ← mul_assoc, hunit, one_mul]
  dsimp only
  rw [← flagOuterLeftGenerator, ← he]
  exact flagProjectorQR height U H hh I J

end TKBounds
end

section
open scoped Matrix BigOperators
namespace TKBounds

/-- 零起始指标下，QR 对角散度的阶梯系数。 -/
theorem staircaseSum {d : ℕ} (w : Fin d → ℂ) :
    (∑ i, ∑ j, if i < j then w j - w i else 0) =
      ∑ i, (2*(i.val:ℂ) + 1 - d)*w i := by
  classical
  have hlo (i : Fin d) :
      (∑ j : Fin d, if j < i then w i else 0) = (i.val:ℂ)*w i := by
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun j : Fin d => j < i) = Finset.Iio i := by ext; simp
    rw [hset,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]
  have hup (i : Fin d) :
      (∑ j : Fin d, if i < j then w i else 0) = ((d:ℂ)-1-i.val)*w i := by
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun j : Fin d => i < j) = Finset.Ioi i := by ext; simp
    rw [hset,Finset.sum_const,Fin.card_Ioi,nsmul_eq_mul]
    congr 1
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : i.val ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hs (i j : Fin d) : (if i < j then w j-w i else 0) =
      (if i < j then w j else 0) - (if i < j then w i else 0) := by split <;> simp_all
  simp only [hs, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j => if i < j then w j else 0)]
  simp only [hlo,hup]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 一个指标对的两个实切向合成 Hermitian 矩阵的一个下三角元及其负共轭。 -/
private theorem planeEntry {d : ℕ} (H : Mat d) (hH : Herm H) (i j : Fin d) :
    (H j i).re • planeReal i j + (H j i).im • planeImag i j =
      Matrix.single j i (H j i) - Matrix.single i j (H i j) := by
  let a := (H j i).re
  let b := (H j i).im
  have hl : a • (1:ℂ)+b • Complex.I=H j i := by
    apply Complex.ext <;> simp [a,b,Complex.real_smul]
  have hu : a • (1:ℂ)-b • Complex.I=H i j := by
    rw [hH j i]
    apply Complex.ext <;> simp [a,b,Complex.real_smul]
  calc
    _ = Matrix.single j i (a • (1:ℂ)+b • Complex.I) -
        Matrix.single i j (a • (1:ℂ)-b • Complex.I) := by
      simp only [planeReal,planeImag,sub_eq_add_neg,smul_add,smul_neg,Matrix.smul_single,
        Matrix.single_add,← Matrix.single_neg,a,b]
      abel
    _ = _ := by rw [hl,hu]

/-- 所有真实右乘方向合成 QR 切矩阵，不假设一个额外的切向展开式。 -/
theorem qrTangentPlaneSum {d : ℕ} (H : Mat d) (hH : Herm H) :
    (∑ i, ∑ j, if i < j then
      (H j i).re • planeReal i j + (H j i).im • planeImag i j else 0) = qrTangent H := by
  classical
  let lo : Mat d := fun i j => if j < i then H i j else 0
  let hi : Mat d := fun i j => if i < j then H i j else 0
  have he (i j : Fin d) :
      (if i < j then (H j i).re • planeReal i j + (H j i).im • planeImag i j else 0) =
        Matrix.single j i (lo j i) - Matrix.single i j (hi i j) := by
    by_cases h : i < j
    · simpa only [lo,hi,h,ite_true] using planeEntry H hH i j
    · simp [h,lo,hi]
  simp only [he, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j => Matrix.single j i (lo j i)),
    ← Matrix.matrix_eq_sum_single lo, ← Matrix.matrix_eq_sum_single hi]
  ext i j
  change lo i j - hi i j = qrTangent H i j
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [lo,hi,qrTangent,hij,not_lt_of_ge hij.le]
  · subst j
    simp [lo,hi,qrTangent]
  · simp [lo,hi,qrTangent,hij,not_lt_of_ge hij.le]

end TKBounds
end

section
open MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance qrBorelMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance qrBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance qrCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance qrProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

/-- 实 Fréchet 导数的线性性把 QR 向量场分为实际的二平面方向。 -/
theorem qrTestDirectionSum {d : ℕ} (u : Mat d → ℂ) (U H : Mat d) (hH : Herm H) :
    rightFlagDerivative u (qrTangent H) U =
      ∑ i, ∑ j, if i < j then ((H j i).re : ℂ)*rightFlagDerivative u (planeReal i j) U +
          ((H j i).im : ℂ)*rightFlagDerivative u (planeImag i j) U else 0 := by
  rw [← qrTangentPlaneSum H hH]
  simp only [rightFlagDerivative,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · simp [h,mul_add,Complex.real_smul]
  · simp [h]

/-- QR 场的真实 Haar 分部积分。使用未作等行平均的原始阶梯。 -/
theorem unitaryQRIntegration {d : ℕ} [NeZero d] (B : Mat d) (hB : star B = B)
    (u : Mat d → ℂ) (hu : ContDiff ℝ 1 u) :
    (∫ z : FlagUnitary d,
      rightFlagDerivative u (qrTangent (flagConjugate B z)) z +
        (2 * ∑ i, (2*(i.val:ℂ)+1-d)*((flagConjugate B z i i).re : ℂ))*u z ∂flagHaar d) = 0 := by
  classical
  let H := fun z : FlagUnitary d => flagConjugate B z
  let w := fun (z : FlagUnitary d) (i : Fin d) => ((H z i i).re : ℂ)
  let dR := fun i j (z : FlagUnitary d) => rightFlagDerivative u (planeReal i j) z
  let dI := fun i j (z : FlagUnitary d) => rightFlagDerivative u (planeImag i j) z
  let A := fun i j (z : FlagUnitary d) =>
    (w z j-w z i)*u z + realCoefficient B i j z*dR i j z
  let C := fun i j (z : FlagUnitary d) =>
    (w z j-w z i)*u z + imagCoefficient B i j z*dI i j z
  have hHerm (z : FlagUnitary d) : Herm (H z) := by
    have hs : star (H z) = H z := by simp [H,flagConjugate,star_mul,hB,mul_assoc]
    exact fun i j => (congrFun (congrFun hs j) i).symm
  have hcontH : Continuous H :=
    ((((starL' ℝ : Mat d ≃L[ℝ] Mat d).continuous).mul continuous_const).mul
      continuous_id).comp continuous_subtype_val
  have hpart (p : ℂ →L[ℝ] ℝ) (i j : Fin d) :
      Continuous (fun z : FlagUnitary d => ((p (H z i j) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (p.continuous.comp ((flagEntryCLM i j).continuous.comp hcontH))
  have hcD (Y : Mat d) : Continuous (fun z : FlagUnitary d => rightFlagDerivative u Y z) :=
    ((hu.continuous_fderiv (by norm_num)).comp continuous_subtype_val).clm_apply
      (continuous_subtype_val.mul continuous_const)
  have hu' : Continuous (fun z : FlagUnitary d => u z) := hu.continuous.comp continuous_subtype_val
  have hA (i j : Fin d) : Continuous (A i j) :=
    (((hpart Complex.reCLM j j).sub (hpart Complex.reCLM i i)).mul hu').add
      ((hpart Complex.reCLM j i).mul (hcD _))
  have hC (i j : Fin d) : Continuous (C i j) :=
    (((hpart Complex.reCLM j j).sub (hpart Complex.reCLM i i)).mul hu').add
      ((hpart Complex.imCLM j i).mul (hcD _))
  let pair := fun i j (z : FlagUnitary d) => if i<j then A i j z+C i j z else 0
  have hpair (i j : Fin d) : Continuous (pair i j) := by
    by_cases h : i<j
    · simpa only [pair,h,ite_true,Pi.add_def] using (hA i j).add (hC i j)
    · simp [pair,h,continuous_const]
  have hInt {f : FlagUnitary d → ℂ} (hf : Continuous f) : Integrable f (flagHaar d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero (i j : Fin d) : (∫ z, pair i j z ∂flagHaar d) = 0 := by
    by_cases h : i<j
    · obtain ⟨ha,hc⟩ := unitaryPairIntegration B i j h u hu
      simp only [pair,h,ite_true,integral_add (hInt (hA i j)) (hInt (hC i j))]
      change (∫ z, A i j z ∂flagHaar d) + (∫ z, C i j z ∂flagHaar d) = 0
      simpa only [A,C,w,H,dR,dI,Complex.ofReal_sub,zero_add] using congrArg₂ (·+·) ha hc
    · simp [pair,h]
  have point (z : FlagUnitary d) :
      rightFlagDerivative u (qrTangent (H z)) z +
        (2 * ∑ i, (2*(i.val:ℂ)+1-d)*w z i)*u z = ∑ i, ∑ j, pair i j z := by
    rw [qrTestDirectionSum _ _ _ (hHerm z), ← staircaseSum (w z)]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i<j
    · simp only [pair,A,C,h,ite_true,dR,dI,realCoefficient,imagCoefficient,H,w]
      ring
    · simp [pair,h]
  calc
    _ = ∫ z, ∑ i, ∑ j, pair i j z ∂flagHaar d := integral_congr_ae (.of_forall point)
    _ = ∑ i, ∑ j, ∫ z, pair i j z ∂flagHaar d := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt (hpair i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hInt (hpair i j))
    _ = 0 := by simp [hzero]

end TKBounds
end
