import Papers.TrimmedKeyl487.FlowReadout
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Trace

section
open scoped BigOperators
namespace TKBounds

noncomputable def flagTensorAction {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d) :
    Matrix (FlagIndices height) (FlagIndices height) ℂ :=
  fun I J => ∏ b, ∏ j, A (I b j) (J b j)

/-- 全部有序张量槽同时作用；中间指标可逐槽独立求和。 -/
theorem flagTensorActionMul {d n : ℕ} (height : Fin n → Fin (d+1)) (A B : Mat d) :
    flagTensorAction height (A*B) = flagTensorAction height A * flagTensorAction height B := by
  classical
  ext I J
  simp only [flagTensorAction,Matrix.mul_apply]
  simp_rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro K _
  simp only [Finset.prod_mul_distrib]

theorem flagTensorActionOne {d n : ℕ} (height : Fin n → Fin (d+1)) :
    flagTensorAction height (1:Mat d) = 1 := by
  classical
  ext I J
  by_cases h : I=J
  · subst J; simp [flagTensorAction]
  · have hne : ∃ b j, I b j ≠ J b j := by
      by_contra! hall
      exact h (funext fun b => funext (hall b))
    obtain ⟨b,j,hj⟩ := hne
    simp only [flagTensorAction,Matrix.one_apply,h,↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ b)
      (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))

theorem flagTensorActionStar {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d) :
    flagTensorAction height A.conjTranspose = (flagTensorAction height A).conjTranspose := by
  ext I J
  simp [flagTensorAction,Matrix.conjTranspose_apply]

theorem flagTensorActionUnitary {d n : ℕ} (height : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    flagTensorAction height U ∈ unitary (Matrix (FlagIndices height) (FlagIndices height) ℂ) := by
  obtain ⟨hl,hr⟩ := Unitary.mem_iff.mp U.property
  apply Unitary.mem_iff.mpr
  change (flagTensorAction height U).conjTranspose * flagTensorAction height U = 1 ∧
    flagTensorAction height U * (flagTensorAction height U).conjTranspose = 1
  change U.val.conjTranspose*U.val=1 at hl
  change U.val*U.val.conjTranspose=1 at hr
  simp only [← flagTensorActionStar,← flagTensorActionMul,hl,hr,flagTensorActionOne,and_self]

/-- 行列式按行多线性展开，给出真实外幂坐标的张量作用。 -/
theorem columnTensorAction {d h : ℕ} (hd : h ≤ d) (A U : Mat d) (I : Fin h → Fin d) :
    columnMinor hd (A*U) I = ∑ J : Fin h → Fin d,
      (∏ j, A (I j) (J j))*columnMinor hd U J := by
  classical
  let e := Fin.castLE hd
  let r := fun (k : Fin d) (j : Fin h) => U k (e j)
  let L := (Matrix.detRowAlternating (n:=Fin h) (R:=ℂ)).toMultilinearMap
  have hmat : (A*U).submatrix I e = fun i => ∑ k, A (I i) k • r k := by
    ext i j; simp [Matrix.mul_apply,r,Finset.sum_apply]
  change L ((A*U).submatrix I e) = _
  rw [hmat,L.map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [L.map_smul_univ]
  rfl

/-- 任意有限列高及任意环境矩阵都满足 R(A)v(U)=v(AU)。 -/
theorem tensorActionOnFlag {d n : ℕ} (height : Fin n → Fin (d+1)) (A U : Mat d) :
    (flagTensorAction height A).mulVec (flagAmplitude height U) = flagAmplitude height (A*U) := by
  classical
  funext I
  let r := fun (b : Fin n) (K : Fin (height b).val → Fin d) =>
    (∏ j, A (I b j) (K j))*columnMinor (Nat.le_of_lt_succ (height b).isLt) U K
  symm
  calc
    _ = ∏ b, ∑ K, r b K := Finset.prod_congr rfl (fun b _ => columnTensorAction _ A U (I b))
    _ = ∑ J : FlagIndices height, ∏ b, r b (J b) := Fintype.prod_sum r
    _ = _ := by
      change _ = ∑ J : FlagIndices height, flagTensorAction height A I J*flagAmplitude height U J
      apply Finset.sum_congr rfl
      intro J _
      simp only [r,Finset.prod_mul_distrib,flagTensorAction,flagAmplitude]

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

def initialFlagIndex {d n : ℕ} (h : Fin n → Fin (d+1)) : FlagIndices h :=
  fun b => Fin.castLE (Nat.le_of_lt_succ (h b).isLt)

def columnPrefix {d h : ℕ} (p : ℕ) (I : Fin h → Fin d) : Finset (Fin h) :=
  Finset.univ.filter fun j => (I j).val < p

def flagPrefixWeight {d n : ℕ} (h : Fin n → Fin (d+1)) (p : ℕ) (I : FlagIndices h) : ℕ :=
  ∑ b, (columnPrefix p (I b)).card

theorem initialFlagValue {d n : ℕ} (h : Fin n → Fin (d+1)) :
    flagAmplitude h (1:Mat d) (initialFlagIndex h)=1 := by
  simp [flagAmplitude,initialFlagIndex,highestMinorAtOne]

private theorem prefixInitialCard {d h : ℕ} (hd : h ≤ d) (p : ℕ) :
    (columnPrefix p (Fin.castLE hd)).card = min p h := by
  classical
  by_cases hp : p < h
  · let q : Fin h := ⟨p,hp⟩
    have he : columnPrefix p (Fin.castLE hd) = Finset.Iio q := by
      ext i
      simp [columnPrefix,q,Fin.lt_def]
    rw [he,Fin.card_Iio,min_eq_left hp.le]
  · have hh := le_of_not_gt hp
    have he : columnPrefix p (Fin.castLE hd) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro j _
      exact j.isLt.trans_le hh
    simp [he,min_eq_right hh]

private theorem prefixCardBound {d h : ℕ} (p : ℕ) (I : Fin h → Fin d) (hinj : Function.Injective I) :
    (columnPrefix p I).card ≤ min p h := by
  let S := columnPrefix p I
  let send := fun j : S => (⟨(I j.val).val,(Finset.mem_filter.mp j.property).2⟩ : Fin p)
  have hi : Function.Injective send := by
    intro a b he
    exact Subtype.ext (hinj (Fin.ext (congrArg (fun j : Fin p => j.val) he)))
  have hl := Fintype.card_le_of_injective _ hi
  refine le_min ?_ ?_
  · simpa only [Fintype.card_coe,Fintype.card_fin] using hl
  · simpa using Finset.card_le_univ S

/-- 达到最高前缀占用次数时，每一列只能是最初若干行的一个置换。 -/
theorem highestPrefixPermutations {d n : ℕ} (h : Fin n → Fin (d+1)) (I : FlagIndices h)
    (hinj : ∀ b, Function.Injective (I b))
    (heq : ∀ p, flagPrefixWeight h p I = flagPrefixWeight h p (initialFlagIndex h)) :
    ∀ b, ∃ σ : Equiv.Perm (Fin (h b).val), ∀ j, I b j = initialFlagIndex h b (σ j) := by
  classical
  intro b
  let p := (h b).val
  have hle (a : Fin n) : (columnPrefix p (I a)).card ≤ (columnPrefix p (initialFlagIndex h a)).card := by
    rw [initialFlagIndex,prefixInitialCard]
    exact prefixCardBound p (I a) (hinj a)
  have he : (columnPrefix p (I b)).card = (columnPrefix p (initialFlagIndex h b)).card := by
    by_contra hn
    have hlt := Finset.sum_lt_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => hle a)
      ⟨b,Finset.mem_univ _,lt_of_le_of_ne (hle b) hn⟩
    exact (ne_of_lt hlt) (heq p)
  rw [initialFlagIndex,prefixInitialCard,min_self] at he
  have hall : columnPrefix p (I b) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using he.ge)
  have hv (j : Fin (h b).val) : (I b j).val < (h b).val :=
    (Finset.mem_filter.mp (show j ∈ columnPrefix p (I b) by rw [hall]; exact Finset.mem_univ _)).2
  let f := fun j : Fin (h b).val => (⟨(I b j).val,hv j⟩ : Fin (h b).val)
  have hf : Function.Injective f := fun x y hxy => hinj b (Fin.ext (congrArg (fun j : Fin (h b).val => j.val) hxy))
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩,fun j => Fin.ext rfl⟩

/-- 重复行在所有旗标向量上给零，是循环空间中真实的坐标约束。 -/
theorem repeatedFlagCoordinate {d n : ℕ} (h : Fin n → Fin (d+1)) (I : FlagIndices h)
    (bad : ¬ ∀ b, Function.Injective (I b)) (U : Mat d) : flagAmplitude h U I=0 := by
  classical
  obtain ⟨b,hb⟩ := not_forall.mp bad
  have witness : ∃ i j, I b i=I b j ∧ i ≠ j := by
    by_contra! hall
    exact hb (fun {i j} hij => hall i j hij)
  obtain ⟨i,j,hij,hne⟩ := witness
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [Matrix.submatrix_apply,hij]

/-- 同一最高权块内的坐标相对于初始坐标总是同一符号，独立于矩阵。 -/
theorem highestCoordinateFactor {d n : ℕ} (h : Fin n → Fin (d+1)) (I : FlagIndices h)
    (hp : ∀ b, ∃ σ : Equiv.Perm (Fin (h b).val), ∀ j, I b j = initialFlagIndex h b (σ j)) :
    ∀ U : Mat d, flagAmplitude h U I = flagAmplitude h (1:Mat d) I *
      flagAmplitude h U (initialFlagIndex h) := by
  classical
  choose σ hσ using hp
  let s := fun b => (((σ b).sign:ℤ):ℂ)
  have hcol (U : Mat d) (b : Fin n) : columnMinor (Nat.le_of_lt_succ (h b).isLt) U (I b) =
      s b * columnMinor (Nat.le_of_lt_succ (h b).isLt) U (initialFlagIndex h b) := by
    let e := initialFlagIndex h b
    let M := U.submatrix e e
    have hm : U.submatrix (I b) e = M.submatrix (σ b) id := by
      ext i j
      change U (I b i) (e j) = U (e (σ b i)) (e j)
      rw [hσ]
    change (U.submatrix (I b) e).det = s b * M.det
    rw [hm,Matrix.det_permute]
  have hv (U : Mat d) : flagAmplitude h U I = (∏ b, s b)*flagAmplitude h U (initialFlagIndex h) := by
    unfold flagAmplitude
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun b _ => hcol U b)
  intro U
  rw [hv U,hv 1,initialFlagValue,mul_one]

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance frameMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance frameBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance frameCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance frameProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

theorem projectorAsOuter {d n : ℕ} (h : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    normalizedFlagProjector h U = (flagNormFactor h : ℂ)⁻¹ •
      Matrix.vecMulVec (flagAmplitude h U) (star (flagAmplitude h U)) := by
  ext I J
  simp [normalizedFlagProjector,flagOuterEntry,Matrix.vecMulVec,div_eq_mul_inv,mul_comm]

/-- 具体投影对左乘酉矩阵协变。 -/
theorem flagProjectorCovariant {d n : ℕ} (h : Fin n → Fin (d+1)) (W U : FlagUnitary d) :
    normalizedFlagProjector h (W*U) =
      flagTensorAction h W * normalizedFlagProjector h U * (flagTensorAction h W).conjTranspose := by
  rw [projectorAsOuter,projectorAsOuter,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,tensorActionOnFlag]
  rfl

noncomputable def cyclicFlagFrame {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) :
    Matrix (FlagIndices h) (FlagIndices h) ℂ :=
  fun I J => ∫ U : FlagUnitary d, normalizedFlagProjector h U I J ∂flagHaar d

theorem flagProjectorContinuous {d n : ℕ} (h : Fin n → Fin (d+1)) (I J : FlagIndices h) :
    Continuous (fun U : FlagUnitary d => normalizedFlagProjector h U I J) :=
  ((flagOuterSmooth h I J).continuous.comp continuous_subtype_val).div_const _

/-- 用真实 Haar 左不变性证明平均矩阵同每个张量酉作用对易。 -/
theorem cyclicFrameCommutes {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (W : FlagUnitary d) :
    flagTensorAction h W * cyclicFlagFrame h = cyclicFlagFrame h * flagTensorAction h W := by
  let R := flagTensorAction h W
  let P := normalizedFlagProjector h
  let μ := flagHaar d
  let _ : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure _
  have unit : R.conjTranspose*R=1 := (Unitary.mem_iff.mp (flagTensorActionUnitary h W)).1
  have cov (U : FlagUnitary d) : R * P U = P (W*U) * R := by
    change R * P U = normalizedFlagProjector h (W*U) * R
    rw [flagProjectorCovariant]
    change R * P U = R * P U * R.conjTranspose * R
    rw [mul_assoc (R*P U),unit,mul_one]
  have hint (I J : FlagIndices h) : Integrable (fun U => P U I J) μ :=
    (flagProjectorContinuous h I J).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext I J
  calc
    _ = ∫ U, (R*P U) I J ∂μ := by
      simp only [Matrix.mul_apply,cyclicFlagFrame]
      rw [integral_finsetSum Finset.univ (fun k _ => (hint k J).const_mul (R I k))]
      simp only [integral_const_mul]
      rfl
    _ = ∫ U : FlagUnitary d, (P (W*U)*R) I J ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      rw [cov]
    _ = ∫ U : FlagUnitary d, (P U*R) I J ∂μ :=
      integral_mul_left_eq_self (μ:=μ) (fun U : FlagUnitary d => (P U*R) I J) W
    _ = _ := by
      simp only [Matrix.mul_apply,cyclicFlagFrame]
      rw [integral_finsetSum Finset.univ (fun k _ => (hint I k).mul_const (R k J))]
      simp only [integral_mul_const]
      rfl

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

noncomputable def prefixDiagonal (d p : ℕ) (a : ℂ) : Mat d :=
  Matrix.diagonal fun i => if i.val < p then a else 1

private theorem prefixUnit {d p : ℕ} (a : ℂ) (ha : star a*a=1) :
    prefixDiagonal d p a ∈ unitary (Mat d) := by
  apply Unitary.mem_iff.mpr
  have hdiag : (star (prefixDiagonal d p a)) * prefixDiagonal d p a = 1 := by
    change (prefixDiagonal d p a).conjTranspose*prefixDiagonal d p a=1
    rw [prefixDiagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    change star (if i.val < p then a else 1)*(if i.val < p then a else 1)=1
    by_cases hp : i.val < p
    · simpa only [hp,↓reduceIte] using ha
    · simp [hp]
  constructor
  · exact hdiag
  · rw [← hdiag]
    change prefixDiagonal d p a * (prefixDiagonal d p a).conjTranspose =
      (prefixDiagonal d p a).conjTranspose * prefixDiagonal d p a
    simp [prefixDiagonal,Matrix.diagonal_mul_diagonal,mul_comm]

theorem prefixTensorEigen {d n : ℕ} (h : Fin n → Fin (d+1)) (p : ℕ) (a : ℂ)
    (x : FlagIndices h → ℂ) (I : FlagIndices h) :
    (flagTensorAction h (prefixDiagonal d p a)).mulVec x I = a^flagPrefixWeight h p I*x I := by
  classical
  change (∑ J, flagTensorAction h (prefixDiagonal d p a) I J*x J) = _
  rw [Finset.sum_eq_single I]
  · congr 1
    unfold flagTensorAction flagPrefixWeight columnPrefix prefixDiagonal
    simp only [Matrix.diagonal_apply_eq]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro b _
    rw [← Finset.prod_filter,Finset.prod_const]
  · intro J _ hne
    have hd : ∃ b j, I b j ≠ J b j := by
      by_contra! hall
      exact hne (funext fun b => funext (fun j => (hall b j).symm))
    obtain ⟨b,j,hj⟩ := hd
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [prefixDiagonal,hj]
  · simp

private theorem prefixBase {d n : ℕ} (h : Fin n → Fin (d+1)) (p : ℕ) (a : ℂ) :
    let D := prefixDiagonal d p a
    (flagTensorAction h D).mulVec (flagAmplitude h (1:Mat d)) =
      a^(flagPrefixWeight h p (initialFlagIndex h)) • flagAmplitude h (1:Mat d) := by
  let D := prefixDiagonal d p a
  have ht : D.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := (show j < i from hij).ne'
    simp [D,prefixDiagonal,hne]
  let χ := ∏ i, D i i ^ rowsOfColumns h i
  have he (I : FlagIndices h) : (flagTensorAction h D).mulVec (flagAmplitude h (1:Mat d)) I =
      flagAmplitude h (1:Mat d) I * χ := by
    rw [tensorActionOnFlag,mul_one]
    simpa only [one_mul] using triangularFlagAmplitude h (1:Mat d) D ht I
  have hc := he (initialFlagIndex h)
  change (flagTensorAction h (prefixDiagonal d p a)).mulVec _ _ = _ at hc
  rw [prefixTensorEigen,initialFlagValue,mul_one,one_mul] at hc
  funext I
  exact (he I).trans (by simp only [Pi.smul_apply,smul_eq_mul,hc,mul_comm])

private theorem phaseSeparates {m n : ℕ} (hn : m ≠ n) :
    ∃ a : ℂ, star a*a=1 ∧ a^m ≠ a^n := by
  let r : ℝ := Real.pi/((m:ℝ)-n)
  let w : ℂ := (r:ℂ)*Complex.I
  have hdiff : (m:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  refine ⟨Complex.exp w,?_,?_⟩
  · change (starRingEnd ℂ) (Complex.exp w)*Complex.exp w=1
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp [w]
  · intro he
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul] at he
    have h1 : Complex.exp ((m:ℂ)*w-(n:ℂ)*w)=1 := by
      rw [Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)]
    have hw : (m:ℂ)*w-(n:ℂ)*w=(Real.pi:ℂ)*Complex.I := by
      simp only [w,r,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast]
      field_simp
    rw [hw,Complex.exp_pi_mul_I] at h1
    norm_num at h1

/-- 最高向量只占据与初始指标具有相同前缀次数的坐标。 -/
theorem highestVectorWeightSupport {d n : ℕ} (h : Fin n → Fin (d+1)) (I : FlagIndices h)
    (p : ℕ) (hneq : flagPrefixWeight h p I ≠ flagPrefixWeight h p (initialFlagIndex h)) :
    flagAmplitude h (1:Mat d) I=0 := by
  obtain ⟨a,_,hsep⟩ := phaseSeparates hneq
  have he := congrFun (prefixBase h p a) I
  rw [prefixTensorEigen] at he
  change a^flagPrefixWeight h p I*flagAmplitude h (1:Mat d) I =
    a^flagPrefixWeight h p (initialFlagIndex h)*flagAmplitude h (1:Mat d) I at he
  exact (mul_eq_zero.mp (show (a^flagPrefixWeight h p I-a^flagPrefixWeight h p (initialFlagIndex h))*
    flagAmplitude h (1:Mat d) I=0 by rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hsep)

/-- Haar 平均作用于最高向量，在任一前缀次数不匹配的坐标严格为零。 -/
theorem frameKillsOtherWeights {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (I : FlagIndices h)
    (p : ℕ) (hneq : flagPrefixWeight h p I ≠ flagPrefixWeight h p (initialFlagIndex h)) :
    (cyclicFlagFrame h).mulVec (flagAmplitude h (1:Mat d)) I=0 := by
  obtain ⟨a,ha,hsep⟩ := phaseSeparates hneq
  let W : FlagUnitary d := ⟨prefixDiagonal d p a,prefixUnit a ha⟩
  let v := flagAmplitude h (1:Mat d)
  have comm := congrArg (fun M : Matrix (FlagIndices h) (FlagIndices h) ℂ => (M.mulVec v) I)
    (cyclicFrameCommutes h W)
  change ((flagTensorAction h (prefixDiagonal d p a) * cyclicFlagFrame h).mulVec v) I =
    ((cyclicFlagFrame h * flagTensorAction h (prefixDiagonal d p a)).mulVec v) I at comm
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,prefixTensorEigen,prefixBase,
    Matrix.mulVec_smul] at comm
  change a^flagPrefixWeight h p I*((cyclicFlagFrame h).mulVec v I) =
    a^flagPrefixWeight h p (initialFlagIndex h)*((cyclicFlagFrame h).mulVec v I) at comm
  exact (mul_eq_zero.mp (show (a^flagPrefixWeight h p I-a^flagPrefixWeight h p (initialFlagIndex h))*
    ((cyclicFlagFrame h).mulVec v I)=0 by rw [sub_mul,comm,sub_self])).resolve_left (sub_ne_zero.mpr hsep)

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance rangeMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance rangeBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance rangeCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance rangeProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

def flagCyclicSpace {d n : ℕ} (h : Fin n → Fin (d+1)) : Submodule ℂ (FlagIndices h → ℂ) :=
  Submodule.span ℂ (Set.range (fun U : FlagUnitary d => flagAmplitude h U))

theorem flagOrbitMem {d n : ℕ} (h : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    flagAmplitude h U ∈ flagCyclicSpace h := Submodule.subset_span ⟨U,rfl⟩

theorem projectorAction {d n : ℕ} (h : Fin n → Fin (d+1)) (U : FlagUnitary d)
    (x : FlagIndices h → ℂ) :
    (normalizedFlagProjector h U).mulVec x =
      ((∑ j, star (flagAmplitude h U j)*x j)/(flagNormFactor h:ℂ)) • flagAmplitude h U := by
  funext i
  let v := flagAmplitude h U
  let C : ℂ := flagNormFactor h
  change (∑ j, (v i*star (v j)/C)*x j) = ((∑ j, star (v j)*x j)/C)*v i
  rw [Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frameApplyEntry {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (x : FlagIndices h → ℂ)
    (i : FlagIndices h) :
    (∫ U : FlagUnitary d, (normalizedFlagProjector h U).mulVec x i ∂flagHaar d) =
      (cyclicFlagFrame h).mulVec x i := by
  change (∫ U, ∑ j, normalizedFlagProjector h U i j*x j ∂flagHaar d) =
    ∑ j, (∫ U, normalizedFlagProjector h U i j ∂flagHaar d)*x j
  rw [integral_finsetSum Finset.univ]
  · simp only [integral_mul_const]
  · intro j _
    exact ((flagProjectorContinuous h i j).mul_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Haar 平均的值域位于实际轨道的复线性张成中，含有连续结果空间。 -/
theorem frameMapsIntoCyclicSpace {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) : (cyclicFlagFrame h).mulVec x ∈ flagCyclicSpace h := by
  let H := flagCyclicSpace h
  let μ := flagHaar d
  let F := fun U : FlagUnitary d => (normalizedFlagProjector h U).mulVec x
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ fun j _ => (flagProjectorContinuous h i j).mul_const (x j)
  have hint : Integrable F μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem (U : FlagUnitary d) : F U ∈ H := by
    change (normalizedFlagProjector h U).mulVec x ∈ H
    rw [projectorAction]
    exact H.smul_mem _ (flagOrbitMem h U)
  have hInt : (∫ U, F U ∂μ) ∈ H :=
    (H.restrictScalars ℝ).convex.integral_mem H.closed_of_finiteDimensional
      (Filter.Eventually.of_forall hmem) hint
  suffices he : (cyclicFlagFrame h).mulVec x = ∫ U, F U ∂μ by rwa [he]
  funext i
  let e : (FlagIndices h → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have he : (∫ U, F U i ∂μ) = (∫ U, F U ∂μ) i := e.integral_comp_comm hint
  rw [← he]
  exact (frameApplyEntry h x i).symm

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

private theorem cyclicCoordinateRelation {d n : ℕ} (h : Fin n → Fin (d+1)) (I J : FlagIndices h)
    (a : ℂ) (hcoord : ∀ U : FlagUnitary d, flagAmplitude h U I = a*flagAmplitude h U J)
    (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h) : x I = a*x J := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨U,rfl⟩ := hy; exact hcoord U
  | zero => simp
  | add y z _ _ hy hz => simp [hy,hz,mul_add]
  | smul b y _ hy => simp [hy,mul_left_comm]

/-- 在真实轨道张成空间内，具有全部最高前缀权的向量都在同一条最高权线上。 -/
theorem cyclicHighestWeightLine {d n : ℕ} (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h)
    (hsupp : ∀ I p, flagPrefixWeight h p I ≠ flagPrefixWeight h p (initialFlagIndex h) → x I=0) :
    x = x (initialFlagIndex h) • flagAmplitude h (1:Mat d) := by
  classical
  funext I
  change x I = x (initialFlagIndex h)*flagAmplitude h (1:Mat d) I
  by_cases hi : ∀ b, Function.Injective (I b)
  · by_cases hsame : ∀ p, flagPrefixWeight h p I = flagPrefixWeight h p (initialFlagIndex h)
    · have hh := highestCoordinateFactor h I (highestPrefixPermutations h I hi hsame)
      exact (cyclicCoordinateRelation h I (initialFlagIndex h) _ (fun U => hh U) x hx).trans (mul_comm _ _)
    · obtain ⟨p,hp⟩ := not_forall.mp hsame
      rw [highestVectorWeightSupport h I p hp,hsupp I p hp,mul_zero]
  · have hz : x I=0 := by
      simpa using cyclicCoordinateRelation h I (initialFlagIndex h) 0
        (fun U => by simp [repeatedFlagCoordinate h I hi U.val]) x hx
    rw [repeatedFlagCoordinate h I hi (1:Mat d),hz,mul_zero]

/-- 群作用与 Haar 平均对易。最高权线为一维，将同一个本征值传至全部轨道及其线性张成。 -/
theorem cyclicFrameScalar {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) :
    ∃ c : ℂ, ∀ x ∈ flagCyclicSpace h, (cyclicFlagFrame h).mulVec x = c • x := by
  let S := cyclicFlagFrame h
  let v := flagAmplitude h (1:Mat d)
  let c := S.mulVec v (initialFlagIndex h)
  have hb : S.mulVec v = c • v := cyclicHighestWeightLine h _ (frameMapsIntoCyclicSpace h _)
    (fun I p hp => frameKillsOtherWeights h I p hp)
  have horbit (U : FlagUnitary d) : S.mulVec (flagAmplitude h U) = c • flagAmplitude h U := by
    let R := flagTensorAction h U
    have hv : R.mulVec v = flagAmplitude h U := by simpa [R,v] using tensorActionOnFlag h U.val (1:Mat d)
    have hcomm : R*S=S*R := cyclicFrameCommutes h U
    rw [← hv,Matrix.mulVec_mulVec,← hcomm,← Matrix.mulVec_mulVec,hb,Matrix.mulVec_smul]
  refine ⟨c,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨U,rfl⟩ := hy; exact horbit U
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mulVec_add,hy,hz,smul_add]
  | smul b y _ hy => rw [Matrix.mulVec_smul,hy,smul_comm]

/-- 恒等分解，在显式最高权向量的整个循环空间上成立，所有有限形状统一覆盖。 -/
theorem cyclicHaarResolution {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) :
    ∀ x ∈ flagCyclicSpace h,
      (Module.finrank ℂ (flagCyclicSpace h):ℂ) • (cyclicFlagFrame h).mulVec x = x := by
  let H := flagCyclicSpace h
  let E := FlagIndices h → ℂ
  let T : E →ₗ[ℂ] E := (cyclicFlagFrame h).toLin'
  let T' := T.codRestrict H (fun x => frameMapsIntoCyclicSpace h x)
  obtain ⟨c,hc⟩ := cyclicFrameScalar h
  have he : T'.comp H.subtype = c • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hc x.val x.property
  have htr : LinearMap.trace ℂ E T = 1 := (Matrix.trace_toLin'_eq _).trans (normalizedHaarTrace h)
  have hv : (1:ℂ)=c*(Module.finrank ℂ H:ℂ) := calc
    _ = LinearMap.trace ℂ E (H.subtype.comp T') := htr.symm
    _ = LinearMap.trace ℂ H (T'.comp H.subtype) := LinearMap.trace_comp_comm' T' H.subtype
    _ = _ := by rw [he,map_smul,LinearMap.trace_id]; rfl
  intro x hx
  rw [hc x hx,smul_smul,mul_comm,← hv,one_smul]

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance bornMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance bornBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance bornCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance bornProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

noncomputable def cyclicFlagWeight {d n : ℕ} (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (U : FlagUnitary d) : ℝ :=
  (Module.finrank ℂ (flagCyclicSpace h):ℝ)/(flagNormFactor h:ℝ)*
    Complex.normSq (∑ j, star (flagAmplitude h U j)*x j)

private theorem weightContinuous {d n : ℕ} (h : Fin n → Fin (d+1)) (x : FlagIndices h → ℂ) :
    Continuous (cyclicFlagWeight h x) :=
  continuous_const.mul (Complex.continuous_normSq.comp (continuous_finsetSum _ (fun i _ =>
    (((flagAmplitudeSmooth h i).continuous.comp continuous_subtype_val).star.mul_const (x i)))))

private theorem weightAsQuadratic {d n : ℕ} (h : Fin n → Fin (d+1)) (x : FlagIndices h → ℂ)
    (U : FlagUnitary d) :
    (cyclicFlagWeight h x U:ℂ) =
      ∑ i, ((Module.finrank ℂ (flagCyclicSpace h):ℂ)*star (x i))*
        (normalizedFlagProjector h U).mulVec x i := by
  let z := ∑ i, star (flagAmplitude h U i)*x i
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  let C : ℂ := flagNormFactor h
  have hz : star z = ∑ i, star (x i)*flagAmplitude h U i := by simp [z,star_sum,mul_comm]
  rw [projectorAction]
  simp only [cyclicFlagWeight,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self,Pi.smul_apply,smul_eq_mul]
  change D/C*(star z*z) = ∑ i, (D*star (x i))*(z/C*flagAmplitude h U i)
  rw [hz]
  calc
    _ = (D*z/C)*(∑ i, star (x i)*flagAmplitude h U i) := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- 对循环空间内任意向量，真实 Keyl 旗标 Born 密度的积分等于该向量平方范数。 -/
theorem cyclicBornMass {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (x : FlagIndices h → ℂ)
    (hx : x ∈ flagCyclicSpace h) :
    (∫ U : FlagUnitary d, cyclicFlagWeight h x U ∂flagHaar d) = ∑ i, Complex.normSq (x i) := by
  let μ := flagHaar d
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  have hw := (weightContinuous h x).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have hj (i : FlagIndices h) : Continuous (fun U : FlagUnitary d => (normalizedFlagProjector h U).mulVec x i) :=
    continuous_finsetSum _ (fun j _ => (flagProjectorContinuous h i j).mul_const (x j))
  have hres (i : FlagIndices h) : D*(cyclicFlagFrame h).mulVec x i = x i :=
    congrFun (cyclicHaarResolution h x hx) i
  apply Complex.ofReal_injective
  calc
    _ = ∫ U, (cyclicFlagWeight h x U:ℂ) ∂μ := (Complex.ofRealCLM.integral_comp_comm hw).symm
    _ = ∫ U, ∑ i, (D*star (x i))*(normalizedFlagProjector h U).mulVec x i ∂μ := by
      apply integral_congr_ae; filter_upwards with U; exact weightAsQuadratic h x U
    _ = ∑ i, (D*star (x i))*(cyclicFlagFrame h).mulVec x i := by
      rw [integral_finsetSum (μ:=μ) (f:=fun i (U : FlagUnitary d) => (D*star (x i))*(normalizedFlagProjector h U).mulVec x i)
        Finset.univ (fun i _ => (continuous_const.mul (hj i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp only [integral_const_mul,frameApplyEntry,μ]
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.normSq_eq_conj_mul_self,show D*star (x i)*(cyclicFlagFrame h).mulVec x i =
        star (x i)*(D*(cyclicFlagFrame h).mulVec x i) by ring,hres]
      rfl

/-- 归一化纯态给整个酉群上一个实际的、非负的 Born 概率测度。 -/
theorem cyclicPureBornProbability {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h) (hn : ∑ i, Complex.normSq (x i)=1) :
    IsProbabilityMeasure ((flagHaar d).withDensity (fun U => ENNReal.ofReal (cyclicFlagWeight h x U))) := by
  constructor
  have hint := (weightContinuous h x).integrable_of_hasCompactSupport (μ:=flagHaar d) (HasCompactSupport.of_compactSpace _)
  have hpos : ∀ U : FlagUnitary d, 0 ≤ cyclicFlagWeight h x U := by
    intro U
    unfold cyclicFlagWeight
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpos),cyclicBornMass h x hx,hn]
  simp

end TKBounds
end
