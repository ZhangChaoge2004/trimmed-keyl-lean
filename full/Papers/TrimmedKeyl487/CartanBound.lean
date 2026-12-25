import Papers.TrimmedKeyl487.CartanOrder
import Mathlib.LinearAlgebra.TensorProduct.Basis

section
open scoped TensorProduct
namespace TKBounds

private noncomputable def functionTensorBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :
    ((ι → ℂ) ⊗[ℂ] (κ → ℂ)) ≃ₗ[ℂ] (ι × κ → ℂ) :=
  ((Pi.basisFun ℂ ι).tensorProduct (Pi.basisFun ℂ κ)).equivFun

noncomputable def cartanTensorCoordinates {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1)) :
    (flagCyclicSpace hs ⊗[ℂ] flagCyclicSpace hl) →ₗ[ℂ] (FlagIndices hs × FlagIndices hl → ℂ) :=
  functionTensorBasis.toLinearMap.comp (TensorProduct.map (flagCyclicSpace hs).subtype (flagCyclicSpace hl).subtype)

private theorem tensorCoordinatesPure {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1))
    (x : flagCyclicSpace hs) (y : flagCyclicSpace hl) (p : FlagIndices hs × FlagIndices hl) :
    cartanTensorCoordinates hs hl (x ⊗ₜ[ℂ] y) p=x.val p.1*y.val p.2 := by
  obtain ⟨i,j⟩ := p
  simp [cartanTensorCoordinates,functionTensorBasis,Module.Basis.equivFun_apply,mul_comm]

theorem cartanTensorCoordinatesInjective {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1)) :
    Function.Injective (cartanTensorCoordinates hs hl) := by
  let P := flagCyclicSpace hs
  let Q := flagCyclicSpace hl
  obtain ⟨f,hf⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  obtain ⟨g,hg⟩ := Q.subtype.exists_leftInverse_of_injective Q.ker_subtype
  have hinv : Function.LeftInverse (TensorProduct.map f g) (TensorProduct.map P.subtype Q.subtype) := by
    intro z
    rw [TensorProduct.map_map,hf,hg,TensorProduct.map_id]; rfl
  exact functionTensorBasis.injective.comp hinv.injective

/-- 短、长列纯张量张成空间恰是 mathlib 代数张量积的坐标像。 -/
theorem cartanTensorCoordinatesRange {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1)) :
    LinearMap.range (cartanTensorCoordinates hs hl)=cartanTensorRange hs hl := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      apply Submodule.subset_span
      exact ⟨x,x.property,y,y.property,funext fun p => tensorCoordinatesPure hs hl x y p⟩
    | add a b ha hb => rw [map_add]; exact (cartanTensorRange hs hl).add_mem ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let u : flagCyclicSpace hs := ⟨x,hx⟩
    let v : flagCyclicSpace hl := ⟨y,hy⟩
    exact ⟨u ⊗ₜ[ℂ] v,funext fun p => tensorCoordinatesPure hs hl u v p⟩

/-- 每个原循环寄存器向量经等距重排后，唯一来自实际的短、长两个循环寄存器的张量积。 -/
theorem cartanCyclicTensor {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h) :
    ∃! z : flagCyclicSpace (shortHeights h e) ⊗[ℂ] flagCyclicSpace (longHeights h e),
      cartanTensorCoordinates (shortHeights h e) (longHeights h e) z =
        fun p => x ((cartanIndices h e).symm p) := by
  have hm := cartanCyclicImage h e x hx
  rw [← cartanTensorCoordinatesRange] at hm
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,hz,fun y hy => cartanTensorCoordinatesInjective _ _ (hy.trans hz.symm)⟩

end TKBounds
end

section
open scoped BigOperators TensorProduct
namespace TKBounds

noncomputable def cartanHilbertCoordinates {ι : Type*} [Fintype ι] (H : Submodule ℂ (ι → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ ι) := H.comap (EuclideanSpace.equiv ι ℂ).toLinearMap

private theorem shuffleImage {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : EuclideanSpace ℂ (FlagIndices h)) :
    (fun p => (cartanIsometry h e x) p) = fun p => x ((cartanIndices h e).symm p) := by
  funext p
  simpa only [Equiv.apply_symm_apply] using cartanIsometryCoordinates h e x ((cartanIndices h e).symm p)

/-- 在具体 Hilbert 子空间之间构造论文的线性等距嵌入。 -/
noncomputable def restrictedCartanIsometry {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l) :
    cartanHilbertCoordinates (flagCyclicSpace h) →ₗᵢ[ℂ]
      cartanHilbertCoordinates (cartanTensorRange (shortHeights h e) (longHeights h e)) where
  toLinearMap :=
    (((cartanIsometry h e).toLinearEquiv.toLinearMap).comp
      (cartanHilbertCoordinates (flagCyclicSpace h)).subtype).codRestrict
      (cartanHilbertCoordinates (cartanTensorRange (shortHeights h e) (longHeights h e))) (by
        intro x
        change (fun p => (cartanIsometry h e x.val) p) ∈ cartanTensorRange (shortHeights h e) (longHeights h e)
        rw [shuffleImage]
        exact cartanCyclicImage h e _ x.property)
  norm_map' x := (cartanIsometry h e).norm_map x.val

/-- 任意原寄存器向量的等距像都有唯一的 mathlib 张量坐标。 -/
theorem restrictedCartanTensor {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : cartanHilbertCoordinates (flagCyclicSpace h)) :
    ∃! z : flagCyclicSpace (shortHeights h e) ⊗[ℂ] flagCyclicSpace (longHeights h e),
      cartanTensorCoordinates (shortHeights h e) (longHeights h e) z =
        fun p => ((restrictedCartanIsometry h e x).val) p := by
  change ∃! z, cartanTensorCoordinates (shortHeights h e) (longHeights h e) z =
    fun p => (cartanIsometry h e x.val) p
  rw [shuffleImage]
  exact cartanCyclicTensor h e _ x.property

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

abbrev shortColumnType {d l : ℕ} (h : Fin l → Fin (d+1)) (K : ℕ) := {b : Fin l // (h b).val≤K}
abbrev longColumnType {d l : ℕ} (h : Fin l → Fin (d+1)) (K : ℕ) := {b : Fin l // ¬(h b).val≤K}

noncomputable def trimColumns {d l : ℕ} (h : Fin l → Fin (d+1)) (K : ℕ) :
    Fin (Fintype.card (shortColumnType h K)) ⊕ Fin (Fintype.card (longColumnType h K)) ≃ Fin l :=
  (Equiv.sumCongr (Fintype.equivFin (shortColumnType h K)).symm
    (Fintype.equivFin (longColumnType h K)).symm).trans (Equiv.sumCompl _)

def rowAt {d l : ℕ} (h : Fin l → Fin (d+1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun b => i<(h b).val).card

theorem trimColumnThreshold {d l : ℕ} (h : Fin l → Fin (d+1)) (K : ℕ) :
    (∀ b, (shortHeights h (trimColumns h K) b).val≤K) ∧
      (∀ b, K<(longHeights h (trimColumns h K) b).val) :=
  ⟨fun b => ((Fintype.equivFin (shortColumnType h K)).symm b).property,
   fun b => lt_of_not_ge ((Fintype.equivFin (longColumnType h K)).symm b).property⟩

private theorem rowAdd {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l) (i : ℕ) :
    rowAt h i = rowAt (shortHeights h e) i+rowAt (longHeights h e) i := by
  let f (b : Fin l) : ℕ := if i<(h b).val then 1 else 0
  have he := (e.sum_comp f).symm
  rw [Fintype.sum_sum_type] at he
  simpa only [f,Finset.sum_boole,Nat.cast_id,rowAt,shortHeights,longHeights] using he

/-- 零填充到任意行号。实际切分同时给出 a、短行差和长行最小值。 -/
theorem trimRows {d l : ℕ} (h : Fin l → Fin (d+1)) (K i : ℕ) :
    let e := trimColumns h K
    let a := rowAt h K
    Fintype.card (longColumnType h K)=a ∧
      rowAt (shortHeights h e) i = rowAt h i-a ∧
      rowAt (longHeights h e) i = min (rowAt h i) a := by
  let e := trimColumns h K
  let S := shortHeights h e
  let T := longHeights h e
  let n := Fintype.card (longColumnType h K)
  have hs (q : ℕ) (hq : K≤q) : rowAt S q=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro b _
    exact not_lt.mpr ((trimColumnThreshold h K).1 b |>.trans hq)
  have hl (q : ℕ) (hq : q≤K) : rowAt T q=n := by
    unfold rowAt
    rw [Finset.filter_true_of_mem (fun b _ => lt_of_le_of_lt hq ((trimColumnThreshold h K).2 b))]
    simp [n]
  have hkn : rowAt h K=n := by rw [rowAdd h e K,hs K le_rfl,hl K le_rfl,zero_add]
  refine ⟨hkn.symm,?_⟩
  change rowAt S i=rowAt h i-rowAt h K ∧ rowAt T i=min (rowAt h i) (rowAt h K)
  rw [hkn,rowAdd h e i]
  change rowAt S i=rowAt S i+rowAt T i-n ∧ rowAt T i=min (rowAt S i+rowAt T i) n
  by_cases hi : i≤K
  · rw [hl i hi]; omega
  · have hn : rowAt T i≤n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [hs i (by omega)]; omega

/-- 通过逐列计数，把长列寄存器的槽数精确识别为被丢弃的盒数。 -/
theorem rowBoxCount {d l : ℕ} (h : Fin l → Fin (d+1)) :
    (∑ i, rowsOfColumns h i) = ∑ b, (h b).val := by
  classical
  have oneColumn (b : Fin l) : (∑ i : Fin d, if i.val < (h b).val then 1 else 0 : ℕ)=(h b).val := by
    let E := Fin.castLEEmb (Nat.le_of_lt_succ (h b).isLt)
    have he : Finset.univ.map E=Finset.univ.filter (fun i : Fin d => i.val<(h b).val) := by
      ext i
      simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
      constructor
      · rintro ⟨j,rfl⟩; exact j.isLt
      · exact fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    rw [Finset.sum_boole,← he,Finset.card_map,Finset.card_univ,Fintype.card_fin,Nat.cast_id]
  calc
    _ = ∑ i : Fin d, ∑ b : Fin l, if i.val<(h b).val then 1 else 0 := by
      simp only [Finset.sum_boole,Nat.cast_id,rowsOfColumns]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => oneColumn b

end TKBounds
end

section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
namespace TKBounds

noncomputable local instance compressionRatAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

noncomputable def cartanExponent {d l : ℕ} (h : Fin l → Fin (d+1)) (A : Mat d) (t η : ℝ) :=
  t • sectorGenerator h A+η • sectorGenerator h (A*A)

theorem cartanShortQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix ι ι ℂ) (x : ι × κ → ℂ) :
    sectorQuadratic x (S ⊗ₖ (1:Matrix κ κ ℂ))=∑ j, sectorQuadratic (fun i => x (i,j)) S := by
  have he (i : ι) (j : κ) : (S ⊗ₖ (1:Matrix κ κ ℂ)).mulVec x (i,j)=S.mulVec (fun k => x (k,j)) i := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,Finset.sum_ite_eq]
  simp only [sectorQuadraticDot,dotProduct,Fintype.sum_prod_type,he,Complex.re_sum,Pi.star_apply]
  exact Finset.sum_comm

theorem cartanReindexQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x : ι → ℂ) (A : Matrix ι ι ℂ) :
    sectorQuadratic (fun j => x (e.symm j)) (Matrix.reindex e e A)=sectorQuadratic x A := by
  unfold sectorQuadratic
  congr 1
  change (∑ i, ∑ j, star (x (e.symm i))*x (e.symm j)*A (e.symm i) (e.symm j))=_
  calc
    _ = ∑ i, ∑ j : ι, star (x (e.symm i))*x j*A (e.symm i) j :=
      Finset.sum_congr rfl fun i _ => e.symm.sum_comp _
    _ = _ := e.symm.sum_comp (fun i : ι => ∑ j, star (x i)*x j*A i j)

private theorem reindexExp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : Matrix.reindex e e (exp A)=exp (Matrix.reindex e e A) := by
  have hcont : Continuous (Matrix.reindexRingEquiv ℂ e) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  exact map_exp (Matrix.reindexRingEquiv ℂ e) hcont A

/-- 第 128 行。等距重排把完整指数与短、长两项生成元之和的指数精确交织。 -/
theorem cartanReindexExponential {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (A : Mat d) (t η : ℝ) :
    let V := cartanIndices h e
    Matrix.reindex V V (exp (cartanExponent h A t η)) =
      exp (cartanExponent (shortHeights h e) A t η ⊗ₖ 1 + 1 ⊗ₖ cartanExponent (longHeights h e) A t η) := by
  let V := cartanIndices h e
  dsimp only
  rw [reindexExp]
  congr 1
  have he : Matrix.reindex V V (cartanExponent h A t η)=
      t • Matrix.reindex V V (sectorGenerator h A)+η • Matrix.reindex V V (sectorGenerator h (A*A)) := rfl
  rw [he,cartanGeneratorIntertwining h e A,cartanGeneratorIntertwining h e (A*A)]
  simp only [cartanExponent,smul_add,Matrix.add_kronecker,Matrix.kronecker_add,Matrix.smul_kronecker,Matrix.kronecker_smul]
  simp only [Matrix.kronecker]
  abel

/-- 第 124–128 行。对任意原寄存器向量，短列指数和完整寄存器指数之间只支付一次长列代价。 -/
theorem cartanCompressedExponential {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (A : Mat d) (hA : star A=A) (hn : ‖A‖≤1) {t η : ℝ}
    (ht : 0≤t) (hη : 0≤η) (x : FlagIndices h → ℂ) :
    let V := cartanIndices h e
    let J : ℝ := ∑ b, ((longHeights h e b).val:ℝ)
    sectorQuadratic (fun j => x (V.symm j)) (exp (cartanExponent (shortHeights h e) A t η) ⊗ₖ 1) ≤
      Real.exp (t*J)*sectorQuadratic x (exp (cartanExponent h A t η)) := by
  let V := cartanIndices h e
  let y := fun j => x (V.symm j)
  have hd := cartanDiscardExponential _ _ A hA hn ht hη y
  have hr := cartanReindexQuadratic V x (exp (cartanExponent h A t η))
  rw [cartanReindexExponential] at hr
  dsimp only
  rw [← hr]
  exact hd

/-- 在固定原形状上，真正的短列 Haar 矩经 Cartan 压缩后直接由完整生成元控制。 -/
theorem cartanCompressedFlagMGF {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (A : Mat d) (hA : star A=A) (hn : ‖A‖≤1)
    (t : ℝ) (ht : 0≤t) (ht1 : t<1) (x : FlagIndices h → ℂ) :
    let hs := shortHeights h e
    let V := cartanIndices h e
    let J : ℝ := ∑ b, ((longHeights h e b).val:ℝ)
    let kF := ((positiveRows (rowsOfColumns hs)).card:ℝ)*(Matrix.trace (A*A)).re
    sectorQuadratic (fun j => x (V.symm j)) (sectorMGF hs A t ⊗ₖ 1) ≤
      Real.exp (t*J+sectorEta t*kF)*sectorQuadratic x (exp (cartanExponent h A t (sectorEta t))) := by
  let hs := shortHeights h e
  let hl := longHeights h e
  let V := cartanIndices h e
  let y := fun j => x (V.symm j)
  let η := sectorEta t
  let S := cartanExponent hs A t η
  let J : ℝ := ∑ b, ((hl b).val:ℝ)
  let kF := ((positiveRows (rowsOfColumns hs)).card:ℝ)*(Matrix.trace (A*A)).re
  have hη : 0 ≤ η := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<1-t)
    change 0 ≤ -t-Real.log (1-t); linarith
  have hshort (z : FlagIndices hs → ℂ) :
      sectorQuadratic z (sectorMGF hs A t) ≤ Real.exp (η*kF)*sectorQuadratic z (exp S) := by
    have hb := cyclicSectorOperatorMGF hs A hA hn t ht ht1 z
    change _ ≤ sectorQuadratic z (exp (t • sectorGenerator hs A+η • (sectorGenerator hs (A*A)+kF • 1))) at hb
    have he : t • sectorGenerator hs A+η • (sectorGenerator hs (A*A)+kF • 1)=S+(η*kF) • 1 := by
      simp only [S,cartanExponent,smul_add,smul_smul,add_assoc]
    rwa [he,cartanShiftExponential,sectorQuadraticScale] at hb
  have hfirst : sectorQuadratic y (sectorMGF hs A t ⊗ₖ (1:Matrix (FlagIndices hl) (FlagIndices hl) ℂ)) ≤
      Real.exp (η*kF)*sectorQuadratic y (exp S ⊗ₖ 1) := by
    rw [cartanShortQuadratic,cartanShortQuadratic,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hshort _
  have hc := cartanCompressedExponential h e A hA hn ht hη x
  change sectorQuadratic y (exp S ⊗ₖ 1) ≤ Real.exp (t*J)*sectorQuadratic x (exp (cartanExponent h A t η)) at hc
  calc
    _ ≤ _ := hfirst
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := by
      change Real.exp (η*kF)*(Real.exp (t*J)*_) = Real.exp (t*J+η*kF)*_
      rw [Real.exp_add]; ring

end TKBounds
end

section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
namespace TKBounds

/-- 从算子范数与实际槽数 N 推出平方生成元的指数代价。 -/
theorem cartanSquareExponential {d l : ℕ} [NeZero d] (h : Fin l → Fin (d+1)) (A : Mat d)
    (hA : star A=A) (hn : ‖A‖≤1) (t η : ℝ) (hη : 0≤η) (x : FlagIndices h → ℂ) :
    let N : ℝ := ∑ b, ((h b).val:ℝ)
    sectorQuadratic x (exp (cartanExponent h A t η)) ≤ Real.exp (η*N)*
      sectorQuadratic x (exp (t • sectorGenerator h A)) := by
  let N : ℝ := ∑ b, ((h b).val:ℝ)
  let X := t • sectorGenerator h A
  let Y := η • sectorGenerator h (A*A)
  let Z := (η*N) • (1:Matrix (FlagIndices h) (FlagIndices h) ℂ)
  have hB : star (A*A)=A*A := by rw [star_mul,hA]
  have hX : star X=X := by
    change star (t • sectorGenerator h A)=_
    rw [star_smul,star_trivial,show star (sectorGenerator h A)=_ from sectorGeneratorSelfAdjoint h A hA]
  have hY : star Y=Y := by
    change star (η • sectorGenerator h (A*A))=_
    rw [star_smul,star_trivial,show star (sectorGenerator h (A*A))=_ from sectorGeneratorSelfAdjoint h _ hB]
  have hZ : star Z=Z := by dsimp only [Z]; rw [star_smul,star_trivial,star_one]
  have hxy : Commute X Y := ((sectorGeneratorsCommute h A (A*A) (by
    change A*(A*A)=A*A*A; rw [mul_assoc])).smul_left t).smul_right η
  have hc : Commute (X+Y) (X+Z) := by
    apply Commute.add_left
    · exact (Commute.refl X).add_right ((Commute.one_right X).smul_right (η*N))
    · exact hxy.symm.add_right ((Commute.one_right Y).smul_right (η*N))
  have hb : ‖A*A‖≤1 := (norm_mul_le A A).trans (by nlinarith [mul_nonneg (norm_nonneg A) (sub_nonneg.mpr hn)])
  have horder (y : FlagIndices h → ℂ) : 0 ≤ sectorQuadratic y (X+Z-(X+Y)) := by
    have hup := (abs_le.mp (cartanDiscardSpectralBounds h (A*A) hB hb y).1).2
    change sectorQuadratic y (sectorGenerator h (A*A))≤N*sectorQuadratic y 1 at hup
    simp only [sectorQuadraticSub,sectorQuadraticAdd,Z,Y,sectorQuadraticScale]
    linarith only [mul_le_mul_of_nonneg_left hup hη]
  have hr := cartanCommutingExpOrder (X+Y) (X+Z) (by rw [star_add,hX,hY])
    (by rw [star_add,hX,hZ]) hc horder x
  change _ ≤ sectorQuadratic x (exp (X+(η*N) • 1)) at hr
  rwa [cartanShiftExponential,sectorQuadraticScale] at hr

/-- 第 128–130 行的单形状未中心化估计。右边只剩 A 的完整逐槽指数。 -/
theorem singleShapeFlagMGF {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (A : Mat d) (hA : star A=A) (hn : ‖A‖≤1) (t : ℝ) (ht : 0≤t) (ht1 : t<1)
    (x : FlagIndices h → ℂ) :
    let hs := shortHeights h e
    let V := cartanIndices h e
    let J : ℝ := ∑ b, ((longHeights h e b).val:ℝ)
    let N : ℝ := ∑ b, ((h b).val:ℝ)
    let kF := ((positiveRows (rowsOfColumns hs)).card:ℝ)*(Matrix.trace (A*A)).re
    sectorQuadratic (fun j => x (V.symm j)) (sectorMGF hs A t ⊗ₖ 1) ≤
      Real.exp (t*J+sectorEta t*(N+kF))*sectorQuadratic x (exp (t • sectorGenerator h A)) := by
  let η := sectorEta t
  let J : ℝ := ∑ b, ((longHeights h e b).val:ℝ)
  let N : ℝ := ∑ b, ((h b).val:ℝ)
  let kF := ((positiveRows (rowsOfColumns (shortHeights h e))).card:ℝ)*(Matrix.trace (A*A)).re
  let q := sectorQuadratic x (exp (t • sectorGenerator h A))
  have hη : 0≤η := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<1-t)
    change 0 ≤ -t-Real.log (1-t); linarith
  have hc := cartanCompressedFlagMGF h e A hA hn t ht ht1 x
  have hs := cartanSquareExponential h A hA hn t η hη x
  calc
    _ ≤ _ := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_pos (t*J+η*kF)).le
    _ = _ := by
      change Real.exp (t*J+η*kF)*(Real.exp (η*N)*q)=Real.exp (t*J+η*(N+kF))*q
      rw [← mul_assoc,← Real.exp_add]
      congr 2; ring

end TKBounds
end
