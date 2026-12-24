import Papers.TrimmedKeyl487.OperatorBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker

section
open scoped BigOperators
namespace TKBounds

abbrev shortHeights {d l m n : ℕ} (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (i : Fin m) := h (e (Sum.inl i))

abbrev longHeights {d l m n : ℕ} (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (i : Fin n) := h (e (Sum.inr i))

noncomputable def cartanIndices {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l) :
    FlagIndices h ≃ FlagIndices (shortHeights h e) × FlagIndices (longHeights h e) :=
  ((Equiv.piCongrLeft (fun b => Fin (h b).val → Fin d) e).symm).trans
    (Equiv.sumPiEquivProdPi (fun b => Fin (h (e b)).val → Fin d))

private theorem indexLeft {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (I : FlagIndices h) (i : Fin m) : (cartanIndices h e I).1 i=I (e (Sum.inl i)) := by
  simp [cartanIndices,Equiv.sumPiEquivProdPi]

private theorem indexRight {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (I : FlagIndices h) (i : Fin n) : (cartanIndices h e I).2 i=I (e (Sum.inr i)) := by
  simp [cartanIndices,Equiv.sumPiEquivProdPi]

noncomputable def cartanIsometry {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l) :
    EuclideanSpace ℂ (FlagIndices h) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (FlagIndices (shortHeights h e) × FlagIndices (longHeights h e)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cartanIndices h e)

theorem cartanIsometryCoordinates {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : EuclideanSpace ℂ (FlagIndices h)) (I : FlagIndices h) :
    (cartanIsometry h e x) (cartanIndices h e I)=x I := by
  simp [cartanIsometry,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']

private theorem splitProduct {l m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin l) (f : Fin l → ℂ) :
    (∏ i, f i)=(∏ i, f (e (Sum.inl i)))*∏ j, f (e (Sum.inr j)) := by
  rw [← e.prod_comp f,Fintype.prod_sum_type]

/-- 同一旗标 U 的真实张量坐标经过重排即为两个因子的坐标乘积。 -/
theorem cartanFlagFactor {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (U : Mat d) (I : FlagIndices h) :
    flagAmplitude h U I=flagAmplitude (shortHeights h e) U (cartanIndices h e I).1 *
      flagAmplitude (longHeights h e) U (cartanIndices h e I).2 := by
  simp only [flagAmplitude,indexLeft,indexRight]
  exact splitProduct e _

noncomputable def cartanTensorRange {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1)) :
    Submodule ℂ (FlagIndices hs × FlagIndices hl → ℂ) :=
  Submodule.span ℂ {z | ∃ x ∈ flagCyclicSpace hs, ∃ y ∈ flagCyclicSpace hl,
    z=fun p => x p.1*y p.2}

/-- 重排把完整的原循环空间嵌入两个循环空间的具体张量积。 -/
theorem cartanCyclicImage {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h) :
    (fun p => x ((cartanIndices h e).symm p)) ∈ cartanTensorRange (shortHeights h e) (longHeights h e) := by
  let E := cartanTensorRange (shortHeights h e) (longHeights h e)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨U,rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨_,flagOrbitMem (shortHeights h e) U,_,flagOrbitMem (longHeights h e) U,?_⟩
    funext p
    simpa only [Equiv.apply_symm_apply] using cartanFlagFactor h e U.val ((cartanIndices h e).symm p)
  | zero => exact E.zero_mem
  | add y z _ _ hy hz => exact E.add_mem hy hz
  | smul a y _ hy => exact E.smul_mem a hy

/-- 任意单体矩阵在原寄存器上的张量作用，重排后恰为两个因子上的 Kronecker 积。 -/
theorem cartanTensorAction {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (A : Mat d) (I J : FlagIndices h) :
    flagTensorAction h A I J =
      Matrix.kronecker (flagTensorAction (shortHeights h e) A) (flagTensorAction (longHeights h e) A)
        (cartanIndices h e I) (cartanIndices h e J) := by
  simp only [Matrix.kronecker,Matrix.kroneckerMap_apply,flagTensorAction,indexLeft,indexRight]
  exact splitProduct e _

end TKBounds
end

section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance cartanRatAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
noncomputable local instance cartanRealAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) := .restrictScalars ℝ ℂ _

private theorem halfPlusHalf {ι : Type*} (H : Matrix ι ι ℂ) (s : ℝ) :
    (s/2) • H+(s/2) • H=s • H := by rw [← add_smul]; congr 1; ring

private theorem quadraticTime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {s : ℝ} (hM : HasDerivAt M D s) (x : ι → ℂ) :
    HasDerivAt (fun a => sectorQuadratic x (M a)) (sectorQuadratic x D) s := by
  let e (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun K => K i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => HasDerivAt.fun_sum (u:=Finset.univ)
    fun j _ => ((e i j).hasFDerivAt.comp_hasDerivAt s hM).const_mul (star (x i)*x j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hh

private theorem nonnegativeExponential {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (hs : star H=H) (hp : ∀ x, 0 ≤ sectorQuadratic x H) (x : ι → ℂ) :
    sectorQuadratic x 1 ≤ sectorQuadratic x (exp H) := by
  let f (s : ℝ) := sectorQuadratic x (exp (s • H))
  let df (s : ℝ) := sectorQuadratic x (H*exp (s • H))
  have hd (s : ℝ) : HasDerivAt f (df s) s := quadraticTime (hasDerivAt_exp_smul_const' H s) x
  have hpos (s : ℝ) : 0 ≤ df s := by
    let X := exp ((s/2) • H)
    have hX : Xᴴ=X := by change star (exp ((s/2) • H))=_; simp only [star_exp,star_smul,star_trivial,hs]; rfl
    have hc : Commute H X := ((Commute.refl H).smul_right (s/2)).exp_right
    have he : X*X=exp (s • H) := by rw [← exp_add_of_commute (Commute.refl ((s/2) • H)),halfPlusHalf]
    have ha : Xᴴ*H*X=H*exp (s • H) := by rw [hX,← hc.eq,mul_assoc,he]
    have h := hp (X.mulVec x)
    rwa [← sectorQuadraticCongruence,ha] at h
  have hm := monotone_of_hasDerivAt_nonneg hd hpos (by norm_num : (0:ℝ)≤1)
  simpa [f] using hm

/-- 论文第 122–127 行所用的指数顺序，仅需对易自伴矩阵及其差的正性。 -/
theorem cartanCommutingExpOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Matrix ι ι ℂ)
    (hS : star S=S) (hT : star T=T) (hc : Commute S T)
    (hle : ∀ x, 0 ≤ sectorQuadratic x (T-S)) (x : ι → ℂ) :
    sectorQuadratic x (exp S) ≤ sectorQuadratic x (exp T) := by
  let A := (1/2:ℝ) • S
  let C := exp A
  let D := T-S
  have hD : star D=D := by simp only [D,star_sub,hT,hS]
  have hcomm : Commute A D := (hc.sub_right (Commute.refl S)).smul_left (1/2:ℝ)
  have hhalf : A+A=S := by simpa only [one_smul] using halfPlusHalf S 1
  have hs : Cᴴ=C := by change star (exp ((1/2:ℝ) • S))=_; simp only [star_exp,star_smul,star_trivial,hS]; rfl
  have hleft : Cᴴ*1*C=exp S := by rw [hs,mul_one,← exp_add_of_commute (Commute.refl A),hhalf]
  have hright : Cᴴ*exp D*C=exp T := by
    rw [hs,← exp_add_of_commute hcomm,← exp_add_of_commute ((Commute.refl A).add_left hcomm.symm)]
    have he : A+D+A=T := by change A+(T-S)+A=T; rw [← hhalf]; abel
    rw [he]
  have h := nonnegativeExponential D hD hle (C.mulVec x)
  rwa [← sectorQuadraticCongruence C 1,← sectorQuadraticCongruence C (exp D),hleft,hright] at h

end TKBounds
end

section
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder
namespace TKBounds

private def slotSet {d n : ℕ} (h : Fin n → Fin (d+1)) (b : Fin n) (j : Fin (h b).val)
    (I : FlagIndices h) (k : Fin d) := Function.update I b (Function.update (I b) j k)

private theorem slotTwice {d n : ℕ} (h : Fin n → Fin (d+1)) (b : Fin n) (j : Fin (h b).val)
    (I : FlagIndices h) (k r : Fin d) : slotSet h b j (slotSet h b j I k) r=slotSet h b j I r := by
  funext c q
  by_cases hc : c=b
  · subst c; by_cases hq : q=j <;> simp [slotSet,hq]
  · simp [slotSet,Function.update_of_ne hc]

private theorem slotSame {d n : ℕ} (h : Fin n → Fin (d+1)) (b : Fin n) (j : Fin (h b).val)
    (I : FlagIndices h) : slotSet h b j I (I b j)=I := by simp [slotSet]

private noncomputable def slotFibers {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (b : Fin n) (j : Fin (h b).val) :
    FlagIndices h ≃ {I : FlagIndices h // I b j=0} × Fin d where
  toFun I := (⟨slotSet h b j I 0,by simp [slotSet]⟩,I b j)
  invFun p := slotSet h b j p.1.val p.2
  left_inv I := by
    change slotSet h b j (slotSet h b j I 0) (I b j)=I
    rw [slotTwice,slotSame]
  right_inv p := by
    obtain ⟨⟨I,hI⟩,k⟩ := p
    apply Prod.ext
    · apply Subtype.ext
      change slotSet h b j (slotSet h b j I k) 0=I
      rw [slotTwice,← hI,slotSame]
    · simp [slotSet]

private noncomputable def singleSlotForm {d n : ℕ} (h : Fin n → Fin (d+1)) (b : Fin n) (j : Fin (h b).val)
    (x : FlagIndices h → ℂ) (A : Mat d) : ℝ :=
  ∑ I, (star (x I)*(∑ k, A (I b j) k*x (slotSet h b j I k))).re

private theorem slotAsFibers {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (b : Fin n) (j : Fin (h b).val)
    (x : FlagIndices h → ℂ) (A : Mat d) :
    singleSlotForm h b j x A = ∑ p : {I : FlagIndices h // I b j=0},
      sectorQuadratic (fun k => x (slotSet h b j p.val k)) A := by
  let f := fun I : FlagIndices h => (star (x I)*(∑ k, A (I b j) k*x (slotSet h b j I k))).re
  rw [singleSlotForm,← (slotFibers h b j).symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p _
  rw [sectorQuadraticDot]
  change (∑ q, (star (x (slotSet h b j p.val q))*
    (∑ k, A (slotSet h b j p.val q b j) k*x (slotSet h b j (slotSet h b j p.val q) k))).re)=_
  simp only [slotTwice,show ∀ q, slotSet h b j p.val q b j=q by intro q; simp [slotSet]]
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Complex.re_sum]

private theorem generatorAsSlotSum {d n : ℕ} (h : Fin n → Fin (d+1)) (A : Mat d)
    (x : FlagIndices h → ℂ) :
    sectorQuadratic x (sectorGenerator h A)=∑ b, ∑ j, singleSlotForm h b j x A := by
  rw [sectorQuadraticDot,sectorGeneratorAction]
  simp only [dotProduct,Pi.star_apply,tensorGenerator,Finset.mul_sum,Complex.re_sum,singleSlotForm,slotSet]
  rw [Finset.sum_comm (s:=Finset.univ (α:=FlagIndices h)) (t:=Finset.univ (α:=Fin n))]
  apply Finset.sum_congr rfl; intro b _
  exact Finset.sum_comm

/-- 单体二次型的任意顺序传递到全部有序张量槽之和。 -/
theorem sectorGeneratorOrder {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A B : Mat d)
    (hab : ∀ y, sectorQuadratic y A ≤ sectorQuadratic y B) (x : FlagIndices h → ℂ) :
    sectorQuadratic x (sectorGenerator h A) ≤ sectorQuadratic x (sectorGenerator h B) := by
  rw [generatorAsSlotSum,generatorAsSlotSum]
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => by
    rw [slotAsFibers,slotAsFibers]; exact Finset.sum_le_sum fun p _ => hab _

theorem sectorGeneratorScalarIdentity {d n : ℕ} (h : Fin n → Fin (d+1)) (a : ℝ) :
    sectorGenerator h (a • (1:Mat d))=((∑ b, ((h b).val:ℝ))*a) • (1:Matrix (FlagIndices h) (FlagIndices h) ℂ) := by
  classical
  apply Matrix.ext_of_mulVec_single; intro k
  rw [sectorGeneratorAction,Matrix.smul_mulVec,Matrix.one_mulVec]
  funext I
  let x : FlagIndices h → ℂ := Pi.single k 1
  have hs (b : Fin n) (j : Fin (h b).val) :
      (∑ q, (a • (1:Mat d)) (I b j) q*x (slotSet h b j I q))=(a:ℂ)*x I := by
    simp [Matrix.one_apply,smul_ite,ite_mul,slotSame,Finset.sum_ite_eq]
  change (∑ b, ∑ j, ∑ q, (a • (1:Mat d)) (I b j) q*x (slotSet h b j I q))=_
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.smul_apply,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp [x,Finset.sum_mul,mul_assoc]

private theorem oneBodyNorm {d : ℕ} (A : Mat d) (hA : ‖A‖ ≤ 1) (x : Fin d → ℂ) :
    |sectorQuadratic x A| ≤ sectorQuadratic x 1 := by
  let y := (EuclideanSpace.equiv (Fin d) ℂ).symm x
  let z := (EuclideanSpace.equiv (Fin d) ℂ).symm (A.mulVec x)
  have hn : ‖z‖≤‖y‖ := (Matrix.l2_opNorm_mulVec A y).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  have hi : inner ℂ y z=dotProduct (star x) (A.mulVec x) :=
    (EuclideanSpace.inner_eq_star_dotProduct y z).trans (dotProduct_comm _ _)
  have hy : (inner ℂ y y).re=sectorQuadratic x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,sectorQuadraticDot,Matrix.one_mulVec]
    exact congrArg Complex.re (dotProduct_comm _ _)
  rw [sectorQuadraticDot,← hi,← hy,inner_self_eq_norm_sq_to_K]
  calc
    _ ≤ ‖inner ℂ y z‖ := Complex.abs_re_le_norm _
    _ ≤ ‖y‖*‖z‖ := norm_inner_le_norm y z
    _ ≤ ‖y‖*‖y‖ := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by simp [pow_two]

/-- J 为实际列高之和，两个符号的谱代价与平方生成元的正性同时成立。 -/
theorem cartanDiscardSpectralBounds {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d)
    (hA : star A=A) (hn : ‖A‖ ≤ 1) (x : FlagIndices h → ℂ) :
    let J : ℝ := ∑ b, ((h b).val:ℝ)
    |sectorQuadratic x (sectorGenerator h A)| ≤ J*sectorQuadratic x 1 ∧
      0 ≤ sectorQuadratic x (sectorGenerator h (A*A)) := by
  have upper := sectorGeneratorOrder h A ((1:ℝ) • (1:Mat d)) (fun y => by
    simpa only [one_smul] using (le_abs_self _).trans (oneBodyNorm A hn y)) x
  have lower := sectorGeneratorOrder h ((-1:ℝ) • (1:Mat d)) A (fun y => by
    rw [sectorQuadraticScale]; linarith only [(abs_le.mp (oneBodyNorm A hn y)).1]) x
  have hb : (A*A).PosSemidef := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self A
    change A.conjTranspose=A at hA
    rwa [hA] at hp
  have positive := sectorGeneratorOrder h ((0:ℝ) • (1:Mat d)) (A*A) (fun y => by
    rw [sectorQuadraticScale,zero_mul,sectorQuadraticDot]
    exact (Complex.nonneg_iff.mp (hb.dotProduct_mulVec_nonneg y)).1) x
  rw [sectorGeneratorScalarIdentity,sectorQuadraticScale,mul_one] at upper
  rw [sectorGeneratorScalarIdentity,sectorQuadraticScale,mul_neg_one,neg_mul] at lower
  rw [sectorGeneratorScalarIdentity,mul_zero,sectorQuadraticScale,zero_mul] at positive
  exact ⟨abs_le.mpr ⟨lower,upper⟩,positive⟩

end TKBounds
end

section
open scoped Matrix BigOperators
namespace TKBounds

private theorem atIdentity {d l : ℕ} (h : Fin l → Fin (d+1)) (B : Mat d) (i j : FlagIndices h) :
    HasDerivAt (fun s : ℝ => flagTensorAction h (1+s • B) i j) (sectorGenerator h B i j) 0 := by
  let p := fun s : ℝ => (1:Mat d)+s • B
  have h0 : p 0=1 := by simp [p]
  have hd (k r : Fin d) : HasDerivAt (fun s => p s k r) ((B*p 0) k r) 0 := by
    rw [h0,mul_one]
    simpa [p] using (((hasDerivAt_id (0:ℝ)).smul_const (B k r)).const_add ((1:Mat d) k r))
  simpa only [h0,flagTensorActionOne,mul_one] using sectorTensorActionDerivative h p B 0 hd i j

/-- 对完整张量坐标矩阵证明生成元重排为 Kronecker 和。 -/
theorem cartanGeneratorIntertwining {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (B : Mat d) :
    let V := cartanIndices h e
    Matrix.reindex V V (sectorGenerator h B) =
      Matrix.kronecker (sectorGenerator (shortHeights h e) B) 1 +
      Matrix.kronecker 1 (sectorGenerator (longHeights h e) B) := by
  let V := cartanIndices h e
  let hs := shortHeights h e
  let hl := longHeights h e
  dsimp only
  ext i j
  let I := V.symm i
  let J := V.symm j
  have he : (fun s : ℝ => flagTensorAction h (1+s • B) I J) = fun s =>
      flagTensorAction hs (1+s • B) i.1 j.1*flagTensorAction hl (1+s • B) i.2 j.2 := by
    funext s
    have p := cartanTensorAction h e (1+s • B) I J
    change flagTensorAction h (1+s • B) I J =
      flagTensorAction hs (1+s • B) (V I).1 (V J).1 * flagTensorAction hl (1+s • B) (V I).2 (V J).2 at p
    simpa only [I,J,Equiv.apply_symm_apply] using p
  have hd := atIdentity h B I J
  rw [he] at hd
  have hprod := (atIdentity hs B i.1 j.1).mul (atIdentity hl B i.2 j.2)
  have res := hd.unique hprod
  change sectorGenerator h B I J =
    sectorGenerator hs B i.1 j.1*(1:Matrix (FlagIndices hl) (FlagIndices hl) ℂ) i.2 j.2+
    (1:Matrix (FlagIndices hs) (FlagIndices hs) ℂ) i.1 j.1*sectorGenerator hl B i.2 j.2
  simpa only [zero_smul,add_zero,flagTensorActionOne] using res

/-- 在每个向量上落实 V T=(T_short⊗I+I⊗T_long)V，包含整个循环寄存器。 -/
theorem cartanGeneratorAction {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (B : Mat d) (x : FlagIndices h → ℂ) (i : FlagIndices (shortHeights h e) × FlagIndices (longHeights h e)) :
    (sectorGenerator h B).mulVec x ((cartanIndices h e).symm i) =
      (Matrix.kronecker (sectorGenerator (shortHeights h e) B) 1+
        Matrix.kronecker 1 (sectorGenerator (longHeights h e) B)).mulVec
        (fun j => x ((cartanIndices h e).symm j)) i := by
  let V := cartanIndices h e
  rw [← cartanGeneratorIntertwining h e B]
  exact (Equiv.sum_comp V.symm (fun j => sectorGenerator h B (V.symm i) j*x j)).symm

end TKBounds
end

section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
namespace TKBounds

noncomputable local instance discardRatAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
noncomputable local instance discardRealAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) := .restrictScalars ℝ ℂ _

private def liftShortRing (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Matrix ι ι ℂ →+* Matrix (ι × κ) (ι × κ) ℂ where
  toFun A := A ⊗ₖ (1:Matrix κ κ ℂ)
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul,one_mul]
  map_add' A B := Matrix.add_kronecker A B _

private theorem shortExp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) : exp A ⊗ₖ (1:Matrix κ κ ℂ)=exp (A ⊗ₖ 1) := by
  have hcont : Continuous (liftShortRing ι κ) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    have he : Continuous (fun M : Matrix ι ι ℂ => M i.1 j.1) :=
      (continuous_apply j.1).comp (continuous_apply i.1)
    exact he.mul_const ((1:Matrix κ κ ℂ) i.2 j.2)
  exact map_exp (liftShortRing ι κ) hcont A

private theorem scalarExp {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) :
    exp (a • (1:Matrix ι ι ℂ))=Real.exp a • (1:Matrix ι ι ℂ) := by
  simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
    (algebraMap_exp_comm (𝔸:=Matrix ι ι ℂ) a).symm

theorem cartanShiftExponential {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (S : Matrix ι ι ℂ) :
    exp (S+a • 1)=Real.exp a • exp S := by
  rw [add_comm,exp_add_of_commute ((Commute.one_left S).smul_left a),scalarExp,Matrix.smul_mul,one_mul]

private theorem longQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (W : Matrix κ κ ℂ) (x : ι × κ → ℂ) :
    sectorQuadratic x ((1:Matrix ι ι ℂ) ⊗ₖ W)=∑ i, sectorQuadratic (fun j => x (i,j)) W := by
  have he (i : ι) (j : κ) : ((1:Matrix ι ι ℂ) ⊗ₖ W).mulVec x (i,j)=W.mulVec (fun k => x (i,k)) j := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,Finset.sum_ite_eq]
  simp only [sectorQuadraticDot,dotProduct,Fintype.sum_prod_type,he,Complex.re_sum,Pi.star_apply]

private theorem liftedCommute {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Matrix ι ι ℂ) (W : Matrix κ κ ℂ) : Commute (S ⊗ₖ (1:Matrix κ κ ℂ)) ((1:Matrix ι ι ℂ) ⊗ₖ W) := by
  change _ * _ = _ * _
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]

private theorem liftLongCost {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Matrix ι ι ℂ) (W : Matrix κ κ ℂ) (K : ℝ) (hS : Sᴴ=S) (hW : Wᴴ=W)
    (hK : ∀ y, 0 ≤ sectorQuadratic y (W+K • 1)) (x : ι × κ → ℂ) :
    sectorQuadratic x (exp S ⊗ₖ (1:Matrix κ κ ℂ)) ≤ Real.exp K *
      sectorQuadratic x (exp (S ⊗ₖ (1:Matrix κ κ ℂ)+(1:Matrix ι ι ℂ) ⊗ₖ W)) := by
  let F := S ⊗ₖ (1:Matrix κ κ ℂ)
  let D := (1:Matrix ι ι ℂ) ⊗ₖ (W+K • 1)
  let E := (1:Matrix ι ι ℂ) ⊗ₖ W
  have hf : star F=F := by change Fᴴ=F; simp only [F,Matrix.conjTranspose_kronecker,hS,Matrix.conjTranspose_one]
  have hd : star D=D := by
    change Dᴴ=D
    simp only [D,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul,star_trivial,hW]
  have hpos (y : ι × κ → ℂ) : 0 ≤ sectorQuadratic y (F+D-F) := by
    rw [add_sub_cancel_left]
    change 0 ≤ sectorQuadratic y ((1:Matrix ι ι ℂ) ⊗ₖ (W+K • 1))
    rw [longQuadratic]; exact Finset.sum_nonneg fun i _ => hK _
  have hc : Commute F (F+D) := (Commute.refl F).add_right (liftedCommute S (W+K • 1))
  have hb := cartanCommutingExpOrder F (F+D) hf (by rw [star_add,hf,hd]) hc hpos x
  have he : F+D=K • 1+(F+E) := by
    change F+((1:Matrix ι ι ℂ) ⊗ₖ (W+K • 1))=_
    rw [Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.one_kronecker_one]; dsimp only [E]; abel
  have hex : exp (F+D)=Real.exp K • exp (F+E) := by
    rw [he,exp_add_of_commute ((Commute.one_left (F+E)).smul_left K),scalarExp,Matrix.smul_mul,one_mul]
  rw [shortExp]
  rwa [hex,sectorQuadraticScale] at hb

/-- 在真实短、长列生成元上支付一次 e^(t J)。 -/
theorem cartanDiscardExponential {d m n : ℕ} [NeZero d] (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1))
    (A : Mat d) (hA : star A=A) (hn : ‖A‖ ≤ 1) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (x : FlagIndices hs × FlagIndices hl → ℂ) :
    let S := t • sectorGenerator hs A+η • sectorGenerator hs (A*A)
    let W := t • sectorGenerator hl A+η • sectorGenerator hl (A*A)
    let J : ℝ := ∑ b, ((hl b).val:ℝ)
    sectorQuadratic x (exp S ⊗ₖ 1) ≤ Real.exp (t*J)*
      sectorQuadratic x (exp (S ⊗ₖ 1+1 ⊗ₖ W)) := by
  dsimp only
  have herm {r : ℕ} (h : Fin r → Fin (d+1)) :
      (t • sectorGenerator h A+η • sectorGenerator h (A*A))ᴴ=t • sectorGenerator h A+η • sectorGenerator h (A*A) := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
      sectorGeneratorSelfAdjoint h A hA,sectorGeneratorSelfAdjoint h (A*A) (by simp [star_mul,hA])]
    simp
  apply liftLongCost _ _ _ (herm hs) (herm hl) _ x
  intro y
  obtain ⟨habs,hpositive⟩ := cartanDiscardSpectralBounds hl A hA hn y
  have h := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 ht
  have h' := mul_nonneg hη hpositive
  simp only [sectorQuadraticAdd,sectorQuadraticScale]
  linarith only [h,h']

end TKBounds
end
