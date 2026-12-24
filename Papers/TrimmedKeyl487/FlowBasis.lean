import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Embedding
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations

section
open scoped BigOperators
namespace TKBounds

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def Herm {d} (A : Mat d) : Prop := ∀ i j, A j i = star (A i j)

/-- Hermitian 矩阵的行向量收缩条件，使用 Euclidean 范数的平方。 -/
def RowContraction {d} (A : Mat d) : Prop :=
  ∀ x : Fin d → ℂ, ∑ j, Complex.normSq (∑ l, x l * A l j) ≤ ∑ j, Complex.normSq (x j)

noncomputable def rowEnergy {d} (A : Mat d) (i : Fin d) : ℝ :=
  ∑ j, Complex.normSq (A i j)

def qrTangent {d} (D : Mat d) : Mat d := fun i j =>
  if j < i then D i j else if i < j then -D i j else 0

/-- 旗标基中，对角读数作用于交换子 HX−XH。 -/
noncomputable def qrDirectional {d} (c : Fin d → ℝ) (H D : Mat d) : ℝ :=
  ∑ i, c i * ((H * qrTangent D - qrTangent D * H) i i).re

noncomputable def upperPair {d} (H D : Mat d) (i j : Fin d) : ℝ :=
  if i < j then 2 * (H i j * D j i).re else 0

theorem squareHerm {d} {A : Mat d} (hA : Herm A) : Herm (A * A) := by
  intro i j
  simp only [Matrix.mul_apply, Complex.star_def, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro l _
  change A j l * A l i = star (A i l) * star (A l j)
  rw [← hA i l, ← hA l j, mul_comm]

theorem squareDiagonal {d} {A : Mat d} (hA : Herm A) (i : Fin d) :
    ((A * A) i i).re = rowEnergy A i := by
  simp only [Matrix.mul_apply, Complex.re_sum, rowEnergy]
  apply Finset.sum_congr rfl
  intro j _
  rw [hA i j]
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem pairSymm {d} {H D : Mat d} (hH : Herm H) (hD : Herm D) (i j : Fin d) :
    (H j i * D i j).re = (H i j * D j i).re := by
  rw [hH i j, hD j i]
  simp [Complex.mul_re]

private theorem diagonalTerm {d} {H D : Mat d} (hH : Herm H) (hD : Herm D) (i j : Fin d) :
    (H i j * qrTangent D j i - qrTangent D i j * H j i).re =
    upperPair H D i j - upperPair H D j i := by
  have hs := pairSymm hH hD i j
  simp only [Complex.mul_re] at hs
  rcases lt_trichotomy i j with h | h | h
  · simp [qrTangent, upperPair, h, not_lt_of_ge h.le, mul_comm (D i j) (H j i)]
    linarith
  · subst j
    simp [qrTangent, upperPair]
  · simp [qrTangent, upperPair, h, not_lt_of_ge h.le, mul_comm (D i j) (H j i)]
    linarith

theorem qrPairExpansion {d} (c : Fin d → ℝ) {H D : Mat d} (hH : Herm H) (hD : Herm D) :
    qrDirectional c H D = ∑ i, ∑ j, (c i - c j) * upperPair H D i j := by
  have diag (i : Fin d) :
      ((H * qrTangent D - qrTangent D * H) i i).re =
      ∑ j, (upperPair H D i j - upperPair H D j i) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Complex.re_sum]
    exact Finset.sum_congr rfl (fun j _ => diagonalTerm hH hD i j)
  simp only [qrDirectional, diag, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => c i * upperPair H D j i)]

private theorem twiceRealBound (z w : ℂ) :
    |2 * (z * star w).re| ≤ Complex.normSq z + Complex.normSq w := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]
  · nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

private theorem weightedPairBound {d} (c : Fin d → ℝ) (k : ℝ) (hc : Antitone c)
    (hk : ∀ i, -k ≤ c i) {H D : Mat d} (hD : Herm D) (i j : Fin d) :
    |(c i - c j) * upperPair H D i j| ≤
      (c i + k) * (Complex.normSq (H i j) + Complex.normSq (D i j)) := by
  have hw : 0 ≤ c i + k := by linarith [hk i]
  have hq := add_nonneg (Complex.normSq_nonneg (H i j)) (Complex.normSq_nonneg (D i j))
  by_cases hij : i < j
  · have hdiff := sub_nonneg.mpr (hc hij.le)
    simp only [upperPair, hij, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg hdiff, hD i j]
    exact mul_le_mul (by linarith [hk j]) (twiceRealBound _ _) (abs_nonneg _) hw
  · simpa [upperPair, hij] using mul_nonneg hw hq

theorem qrCrossBound {d} (c : Fin d → ℝ) (k : ℝ) (hc : Antitone c)
    (hk : ∀ i, -k ≤ c i) {H D : Mat d} (hH : Herm H) (hD : Herm D)
    (hrow : ∀ i, rowEnergy D i ≤ rowEnergy H i) :
    |qrDirectional c H D| ≤ 2 * ∑ i, (c i + k) * rowEnergy H i := by
  rw [qrPairExpansion c hH hD, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (c i + k) * (Complex.normSq (H i j) + Complex.normSq (D i j)) :=
      Finset.sum_le_sum (fun j _ => weightedPairBound c k hc hk hD i j)
    _ = (c i + k) * (rowEnergy H i + rowEnergy D i) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, rowEnergy]
    _ ≤ 2 * ((c i + k) * rowEnergy H i) := by
      have hw : 0 ≤ c i + k := by linarith [hk i]
      nlinarith [mul_nonneg hw (sub_nonneg.mpr (hrow i))]

/-- 两条方向导数估计，右边使用实际矩阵平方的对角元。 -/
theorem qrDirectionalBounds {d : ℕ} (c : Fin d → ℝ) (k : ℝ) (hc : Antitone c)
    (hk : ∀ i, -k ≤ c i) {H : Mat d} (hH : Herm H) (hcontract : RowContraction H) :
    let G := ∑ i, (c i + k) * ((H * H) i i).re
    0 ≤ qrDirectional c H H ∧ qrDirectional c H H ≤ 2 * G ∧
      |qrDirectional c H (H * H)| ≤ 2 * G := by
  dsimp only
  simp_rw [squareDiagonal hH]
  refine ⟨?_, (le_abs_self _).trans (qrCrossBound c k hc hk hH hH (fun _ => le_rfl)), ?_⟩
  · rw [qrPairExpansion c hH hH]
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    by_cases hij : i < j
    · simp only [upperPair, hij, ↓reduceIte]
      apply mul_nonneg (sub_nonneg.mpr (hc hij.le))
      rw [hH i j]
      have he : (H i j * star (H i j)).re = Complex.normSq (H i j) := by
        simp [Complex.mul_re, Complex.normSq_apply]
      rw [he]
      exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
    · simp [upperPair, hij]
  · apply qrCrossBound c k hc hk hH (squareHerm hH)
    intro i
    simpa only [rowEnergy, Matrix.mul_apply] using hcontract (H i)

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

/-- 一列外幂旗标在所选行的 Plücker 坐标。 -/
noncomputable def columnMinor {d h : ℕ} (hd : h ≤ d) (U : Mat d)
    (I : Fin h → Fin d) : ℂ := (U.submatrix I (Fin.castLE hd)).det

private theorem restrictLeadingSum {d h : ℕ} (hd : h ≤ d) (p : Fin d → ℂ)
    (hz : ∀ k : Fin d, h ≤ k.val → p k = 0) :
    ∑ k, p k = ∑ i : Fin h, p (Fin.castLE hd i) := by
  classical
  let e := Fin.castLEEmb hd
  have hs : ∑ k ∈ Finset.univ.map e, p k = ∑ k, p k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    apply hz
    by_contra! hlt
    exact hk (Finset.mem_map.mpr ⟨⟨k.val,hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa [e, Fin.castLEEmb] using hs.symm

/-- 一列的实际行列式对上三角因子的变换律。 -/
theorem triangularColumnMinor {d h : ℕ} (hd : h ≤ d) (U R : Mat d)
    (hR : R.IsUpperTriangular) (I : Fin h → Fin d) :
    columnMinor hd (U*R) I =
      columnMinor hd U I * ∏ j : Fin h, R (Fin.castLE hd j) (Fin.castLE hd j) := by
  let e := Fin.castLE hd
  have hm : (U*R).submatrix I e = U.submatrix I e * R.submatrix e e := by
    ext i j
    change (∑ k, U (I i) k * R k (e j)) = ∑ k, U (I i) (e k) * R (e k) (e j)
    apply restrictLeadingSum hd
    intro k hk
    have hj : e j < k := show j.val < k.val from lt_of_lt_of_le j.isLt hk
    exact mul_eq_zero.mpr (Or.inr (show R k (e j) = 0 from @hR k (e j) hj))
  have ht : (R.submatrix e e).IsUpperTriangular := by
    intro i j hij
    exact hR (show e j < e i from hij)
  change ((U*R).submatrix I e).det = _
  rw [hm, Matrix.det_mul, Matrix.det_of_isUpperTriangular ht]
  rfl

/-- 每列的初始行集定义了最高权向量的一个非零坐标。 -/
theorem highestMinorAtOne {d h : ℕ} (hd : h ≤ d) :
    columnMinor hd (1 : Mat d) (Fin.castLE hd) = 1 := by
  have he : (1 : Mat d).submatrix (Fin.castLE hd) (Fin.castLE hd) = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Fin.castLE_inj]
  simp [columnMinor, he]

def rowsOfColumns {n d : ℕ} (height : Fin n → Fin (d+1)) (i : Fin d) : ℕ :=
  (Finset.univ.filter (fun b => i.val < (height b).val)).card

noncomputable def flagAmplitude {d n : ℕ} (height : Fin n → Fin (d+1)) (U : Mat d)
    (I : (b : Fin n) → Fin (height b).val → Fin d) : ℂ :=
  ∏ b, columnMinor (Nat.le_of_lt_succ (height b).isLt) U (I b)

private theorem leadingProduct {d h : ℕ} (hd : h ≤ d) (p : Fin d → ℂ) :
    (∏ j : Fin h, p (Fin.castLE hd j)) =
      ∏ i : Fin d, if i.val < h then p i else 1 := by
  classical
  let e := Fin.castLEEmb hd
  have hsets : Finset.univ.map e = Finset.univ.filter (fun i : Fin d => i.val < h) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
  rw [← Finset.prod_filter, ← hsets, Finset.prod_map]
  rfl

/-- 多列外幂旗标的实际最高权字符，行指数由列高计算。 -/
theorem triangularFlagAmplitude {d n : ℕ} (height : Fin n → Fin (d+1)) (U R : Mat d)
    (hR : R.IsUpperTriangular) (I : (b : Fin n) → Fin (height b).val → Fin d) :
    flagAmplitude height (U*R) I =
      flagAmplitude height U I * ∏ i : Fin d, R i i ^ rowsOfColumns height i := by
  classical
  simp only [flagAmplitude, triangularColumnMinor _ U R hR, Finset.prod_mul_distrib]
  congr 1
  simp_rw [leadingProduct (p := fun i => R i i)]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

end TKBounds
end

section
open scoped BigOperators Matrix.Norms.Elementwise
namespace TKBounds

abbrev FlagIndices {d n : ℕ} (height : Fin n → Fin (d+1)) :=
  (b : Fin n) → Fin (height b).val → Fin d

/-- 用全部有序指标嵌入外幂张量。外积的共同常数不影响以下微分恒等式。 -/
noncomputable def flagOuterEntry {d n : ℕ} (height : Fin n → Fin (d+1)) (U : Mat d)
    (I J : FlagIndices height) : ℂ := flagAmplitude height U I * star (flagAmplitude height U J)

private theorem starHasDeriv {u : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt u a t) :
    HasDerivAt (fun s => star (u s)) (star a) t :=
  HasFDerivAt.comp_hasDerivAt t Complex.conjCLE.toContinuousLinearMap.hasFDerivAt h

/-- 上三角路径的最高权字符在单位元的实导数。 -/
theorem highestCharacterDerivative {d : ℕ} (τ : Fin d → ℕ) (r : Fin d → ℝ → ℂ)
    (b : Fin d → ℂ) (h0 : ∀ i, r i 0 = 1) (hd : ∀ i, HasDerivAt (r i) (b i) 0) :
    HasDerivAt (fun t => ∏ i, (r i t)^(τ i)) (∑ i, (τ i:ℂ)*b i) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => (r i t)^(τ i)) (fun i _ => (hd i).pow (τ i))
  simpa [h0, smul_eq_mul] using h

/-- 对任意大小的真旗标张量，逐项微分秩一算子。 -/
theorem triangularProjectorDerivative {d n : ℕ} (height : Fin n → Fin (d+1))
    (U R : ℝ → Mat d) (I J : FlagIndices height) (du : ℂ) (b : Fin d → ℝ)
    (ht : ∀ t, (R t).IsUpperTriangular) (h0 : R 0 = 1)
    (hb : ∀ i, HasDerivAt (fun t => R t i i) (b i : ℂ) 0)
    (hu : HasDerivAt (fun t => flagOuterEntry height (U t) I J) du 0) :
    HasDerivAt (fun t => flagOuterEntry height (U t * R t) I J)
      (du + 2*(∑ i, (rowsOfColumns height i : ℂ)*(b i : ℂ)) * flagOuterEntry height (U 0) I J) 0 := by
  classical
  let a := fun t : ℝ => ∏ i, (R t i i)^rowsOfColumns height i
  let β := ∑ i, (rowsOfColumns height i : ℂ)*(b i : ℂ)
  have hdiag (i : Fin d) : R 0 i i = 1 := by simp [h0]
  have ha : HasDerivAt a β 0 :=
    highestCharacterDerivative _ _ _ hdiag hb
  have h1 : a 0 = 1 := by simp [a,hdiag]
  have hβ : star β = β := by simp [β]
  have he : (fun t => flagOuterEntry height (U t*R t) I J) =
      fun t => flagOuterEntry height (U t) I J * (a t * star (a t)) := by
    funext t
    simp only [flagOuterEntry, triangularFlagAmplitude height (U t) (R t) (ht t), star_mul, a]
    ring
  rw [he]
  convert hu.mul (ha.mul (starHasDeriv ha)) using 1
  simp [h1,hβ,β]
  ring

end TKBounds
end

section
open Filter MeasureTheory
open scoped Topology
namespace TKBounds

/-- 右不变测度上常数积分的导数。微分交换由可积控制推出。 -/
theorem haarTranslateDerivativeZero {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [μ.IsMulRightInvariant] (γ : ℝ → G) (u : G → E)
    (du : ℝ → G → E) (bound : G → ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 0)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (fun z => u (z*γ t)) μ)
    (hi : Integrable (fun z => u (z*γ 0)) μ) (hmd : AEStronglyMeasurable (du 0) μ)
    (hb : ∀ᵐ z ∂μ, ∀ t ∈ s, ‖du t z‖ ≤ bound z) (hib : Integrable bound μ)
    (hd : ∀ᵐ z ∂μ, ∀ t ∈ s, HasDerivAt (fun a => u (z*γ a)) (du t z) t) :
    (∫ z, du 0 z ∂μ) = 0 := by
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm hi hmd hb hib hd
  have he : (fun t : ℝ => ∫ z, u (z*γ t) ∂μ) = fun _ => ∫ z, u z ∂μ := by
    funext t
    exact integral_mul_right_eq_self u (γ t)
  change HasDerivAt (fun t : ℝ => ∫ z, u (z*γ t) ∂μ) (∫ z, du 0 z ∂μ) 0 at h
  rw [he] at h
  exact h.unique (hasDerivAt_const 0 _)


/-- 紧群上，连续的平移导数在紧区间与整个群的乘积上自动具有统一界。 -/
theorem compactHaarDerivativeZero {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousMul G] [MeasurableMul G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulRightInvariant] (γ : ℝ → G)
    (u : G → ℂ) (du : ℝ → G → ℂ) (hu : Continuous u)
    (hc : Continuous (fun p : ℝ × G => du p.1 p.2))
    (hd : ∀ z t, HasDerivAt (fun a => u (z*γ a)) (du t z) t) :
    (∫ z, du 0 z ∂μ) = 0 := by
  have huc (t : ℝ) : Continuous (fun z => u (z*γ t)) :=
    hu.comp (continuous_id.mul continuous_const)
  have hdc (t : ℝ) : Continuous (du t) :=
    hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ :=
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
      (isCompact_univ (X := G)) |>.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨K,hK⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn (huc 0).continuousOn
  have hi : Integrable (fun z => u (z*γ 0)) μ := Integrable.of_bound
    (huc 0).aestronglyMeasurable K (.of_forall fun z => hK z (Set.mem_univ z))
  exact haarTranslateDerivativeZero μ γ u du (fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => (huc t).aestronglyMeasurable) hi (hdc 0).aestronglyMeasurable
    (.of_forall fun z t ht => hC (t,z) ⟨ht,Set.mem_univ z⟩) (integrable_const C)
    (.of_forall fun z t _ => hd z t)

/-- 对一条真实右乘曲线的 Leibniz 分部积分。其积分等式从 Haar 右不变性推出。 -/
theorem compactHaarProductRule {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousMul G] [MeasurableMul G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulRightInvariant] (γ : ℝ → G)
    (hγ : Continuous γ) (hz : γ 0 = 1) (a u : G → ℂ) (da du : ℝ → G → ℂ)
    (ha : Continuous a) (hu : Continuous u)
    (hca : Continuous (fun p : ℝ × G => da p.1 p.2))
    (hcu : Continuous (fun p : ℝ × G => du p.1 p.2))
    (hda : ∀ z t, HasDerivAt (fun s => a (z*γ s)) (da t z) t)
    (hdu : ∀ z t, HasDerivAt (fun s => u (z*γ s)) (du t z) t) :
    (∫ z, da 0 z*u z + a z*du 0 z ∂μ) = 0 := by
  have hmove : Continuous (fun p : ℝ × G => p.2*γ p.1) :=
    continuous_snd.mul (hγ.comp continuous_fst)
  have h := compactHaarDerivativeZero μ γ (fun z => a z*u z)
    (fun t z => da t z*u (z*γ t) + a (z*γ t)*du t z) (ha.mul hu)
    ((hca.mul (hu.comp hmove)).add ((ha.comp hmove).mul hcu))
    (fun z t => (hda z t).mul (hdu z t))
  simpa only [hz,mul_one] using h

end TKBounds
end

section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator Topology
namespace TKBounds

abbrev FlagUnitary (d : ℕ) := unitary (Mat d)

noncomputable local instance {d : ℕ} : NormedAlgebra ℚ (Mat d) := .restrictScalars ℚ ℂ (Mat d)
noncomputable local instance {d : ℕ} : NormedAlgebra ℝ (Mat d) := .restrictScalars ℝ ℂ (Mat d)

/-- 有限维酉群在算子范数下闭且有界。 -/
theorem flagUnitaryCompact (d : ℕ) [NeZero d] : CompactSpace (FlagUnitary d) := by
  have hb : Bornology.IsBounded (unitary (Mat d) : Set (Mat d)) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨1, fun x hx => (CStarRing.norm_of_mem_unitary hx).le⟩
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_unitary,hb⟩)

local instance {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
noncomputable local instance {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩

noncomputable def flagHaar (d : ℕ) [NeZero d] : Measure (FlagUnitary d) :=
  haarMeasure (⊤ : PositiveCompacts (FlagUnitary d))

theorem flagHaarProbability (d : ℕ) [NeZero d] : IsProbabilityMeasure (flagHaar d) := by
  constructor
  exact haarMeasure_self (K₀ := (⊤ : PositiveCompacts (FlagUnitary d)))

theorem flagHaarRight (d : ℕ) [NeZero d] : (flagHaar d).IsMulRightInvariant := by
  let μ := flagHaar d
  let _ : IsProbabilityMeasure μ := flagHaarProbability d
  let _ : IsHaarMeasure μ := isHaarMeasure_haarMeasure _
  constructor
  intro g
  exact isHaarMeasure_eq_of_isProbabilityMeasure (μ.map (·*g)) μ

noncomputable def flagRotation {d : ℕ} (Y : Mat d) (hY : star Y = -Y) (t : ℝ) :
    FlagUnitary d :=
  ⟨NormedSpace.exp (t • Y), NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by simp [hY]))⟩

/-- 真实酉群右乘指数曲线的矩阵切向。 -/
theorem rightRotationDerivative {d : ℕ} (Y : Mat d) (hY : star Y = -Y)
    (z : FlagUnitary d) (t : ℝ) :
    HasDerivAt (fun s => ((z * flagRotation Y hY s : FlagUnitary d) : Mat d))
      (((z * flagRotation Y hY t : FlagUnitary d) : Mat d)*Y) t := by
  simpa [flagRotation, mul_assoc] using
    (hasDerivAt_exp_smul_const Y t).const_mul (z : Mat d)

noncomputable def rightFlagDerivative {d : ℕ} (u : Mat d → ℂ) (Y X : Mat d) : ℂ :=
  fderiv ℝ u X (X*Y)

/-- 真实 U(d) Haar 分部积分。测试因子只须在环境矩阵空间上 C¹。 -/
theorem unitaryHaarProductRule {d : ℕ} [NeZero d] (Y : Mat d) (hY : star Y = -Y)
    (a u : Mat d → ℂ) (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 1 u) :
    (∫ z : FlagUnitary d, rightFlagDerivative a Y z * u z +
      a z * rightFlagDerivative u Y z ∂flagHaar d) = 0 := by
  let _ : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d
  let _ : (flagHaar d).IsMulRightInvariant := flagHaarRight d
  let γ := flagRotation Y hY
  have hγ : Continuous γ := Continuous.subtype_mk
    ((differentiable_exp_smul_const ℝ Y).continuous) _
  have hz : γ 0 = 1 := by
    apply Subtype.ext
    simp [γ, flagRotation]
  let move := fun p : ℝ × FlagUnitary d => ((p.2*γ p.1 : FlagUnitary d) : Mat d)
  have hm : Continuous move :=
    continuous_subtype_val.comp (continuous_snd.mul (hγ.comp continuous_fst))
  have hc (f : Mat d → ℂ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun p : ℝ × FlagUnitary d => rightFlagDerivative f Y (move p)) :=
    ((hf.continuous_fderiv (by norm_num)).comp hm).clm_apply (hm.mul continuous_const)
  have hd (f : Mat d → ℂ) (hf : ContDiff ℝ 1 f) (z : FlagUnitary d) (t : ℝ) :
      HasDerivAt (fun s => f ((z*γ s : FlagUnitary d) : Mat d))
        (rightFlagDerivative f Y (move (t,z))) t :=
    HasFDerivAt.comp_hasDerivAt t (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      (rightRotationDerivative Y hY z t)
  have h := compactHaarProductRule (flagHaar d) γ hγ hz (fun z => a z.val) (fun z => u z.val)
    (fun t z => rightFlagDerivative a Y (move (t,z))) (fun t z => rightFlagDerivative u Y (move (t,z)))
    (ha.continuous.comp continuous_subtype_val) (hu.continuous.comp continuous_subtype_val)
    (hc a ha) (hc u hu) (hd a ha) (hd u hu)
  simpa only [move,hz,mul_one] using h

end TKBounds
end
