import Papers.TrimmedKeyl487.SectorMoment
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef

section
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance quadraticMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance quadraticBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩

theorem sectorQuadraticDot {ι : Type*} [Fintype ι] (x : ι → ℂ) (K : Matrix ι ι ℂ) :
    sectorQuadratic x K = (dotProduct (star x) (K.mulVec x)).re := by
  simp only [sectorQuadratic,dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sectorQuadraticCongruence {ι : Type*} [Fintype ι] (C K : Matrix ι ι ℂ) (x : ι → ℂ) :
    sectorQuadratic x (Cᴴ*K*C) = sectorQuadratic (C.mulVec x) K := by
  rw [sectorQuadraticDot,sectorQuadraticDot,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.star_mulVec]

theorem sectorQuadraticAdd {ι : Type*} [Fintype ι] (x : ι → ℂ) (A B : Matrix ι ι ℂ) :
    sectorQuadratic x (A+B)=sectorQuadratic x A+sectorQuadratic x B := by
  simp [sectorQuadratic,mul_add,Finset.sum_add_distrib]

theorem sectorQuadraticSub {ι : Type*} [Fintype ι] (x : ι → ℂ) (A B : Matrix ι ι ℂ) :
    sectorQuadratic x (A-B)=sectorQuadratic x A-sectorQuadratic x B := by
  simp [sectorQuadratic,mul_sub,Finset.sum_sub_distrib]

theorem sectorQuadraticScale {ι : Type*} [Fintype ι] (x : ι → ℂ) (a : ℝ) (A : Matrix ι ι ℂ) :
    sectorQuadratic x (a • A)=a*sectorQuadratic x A := by
  simp only [sectorQuadratic,Matrix.smul_apply,Complex.real_smul]
  simp_rw [show ∀ i j, star (x i)*x j*((a:ℂ)*A i j)=(a:ℂ)*(star (x i)*x j*A i j)
    by intro i j; ring]
  simp [← Finset.mul_sum,Complex.mul_re]

/-- 真实 Haar 矩对每个实权重都是自伴矩阵。 -/
theorem sectorMomentSelfAdjoint {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (g : FlagUnitary d → ℝ) : (sectorMoment h g)ᴴ=sectorMoment h g := by
  ext i j
  simp only [Matrix.conjTranspose_apply,sectorMoment,Complex.star_def,map_mul,map_natCast]
  congr 1
  rw [← integral_conj]
  apply integral_congr_ae; filter_upwards with U
  have hp := congrFun (congrFun (normalizedFlagProjection h U).1 i) j
  change star (normalizedFlagProjector h U j i)=normalizedFlagProjector h U i j at hp
  simp only [Complex.star_def] at hp
  rw [map_mul,Complex.conj_ofReal,hp]

/-- 时间零的真实矩是环境空间中的正交投影。 -/
theorem sectorMGFAtZeroProjection {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d) :
    let P := sectorMGF h A 0
    Pᴴ=P ∧ P*P=P := by
  classical
  let P := sectorMGF h A 0
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  have he : P=D • cyclicFlagFrame h := by
    ext i j; simp [P,D,sectorMGF,sectorMoment,cyclicFlagFrame]
  have hy (x : FlagIndices h → ℂ) : P.mulVec x ∈ flagCyclicSpace h := by
    rw [he,Matrix.smul_mulVec]
    exact (flagCyclicSpace h).smul_mem _ (frameMapsIntoCyclicSpace h x)
  refine ⟨sectorMomentSelfAdjoint h _,Matrix.ext_of_mulVec_single (fun i => ?_)⟩
  change (P*P).mulVec _=P.mulVec _
  rw [← Matrix.mulVec_mulVec]
  set y := P.mulVec (Pi.single i 1)
  change P.mulVec y=y
  rw [he,Matrix.smul_mulVec]
  exact cyclicHaarResolution h y (hy _)

/-- 时间零的二次型在任意环境向量上不超过恒等算子的二次型。 -/
theorem sectorMGFZeroQuadratic {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d)
    (x : FlagIndices h → ℂ) : sectorQuadratic x (sectorMGF h A 0) ≤ sectorQuadratic x 1 := by
  classical
  let P := sectorMGF h A 0
  obtain ⟨hs,hi⟩ := sectorMGFAtZeroProjection h A
  change Pᴴ=P at hs
  change P*P=P at hi
  have he : (1-P)ᴴ*1*(1-P)=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs,mul_one,sub_mul,one_mul,mul_sub,mul_one,hi]
    abel
  have hn (y : FlagIndices h → ℂ) : 0 ≤ sectorQuadratic y 1 := by
    rw [sectorQuadraticDot,Matrix.one_mulVec]
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      simpa only [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] using Complex.normSq_nonneg (y i)
  have hq := hn ((1-P).mulVec x)
  rw [← sectorQuadraticCongruence,he,sectorQuadraticSub] at hq
  exact sub_nonneg.mp hq

end TKBounds
end

section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) := .restrictScalars ℝ ℂ (Matrix ι ι ℂ)

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ (Matrix ι ι ℂ)

noncomputable def sectorEta (s : ℝ) := -s-Real.log (1-s)

private theorem etaDerivative {s : ℝ} (hs : s<1) : HasDerivAt sectorEta (s/(1-s)) s := by
  have h := (hasDerivAt_id s).neg.sub (((hasDerivAt_id s).const_sub 1).log (by linarith : 1-s≠0))
  change HasDerivAt sectorEta (-1- -1/(1-s)) s at h
  apply h.congr_deriv
  field_simp [show 1-s≠0 by linarith]
  ring

private noncomputable def backwardsFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℂ) (t s : ℝ) :=
  exp (((t-s)/2) • S)*exp (((sectorEta t-sectorEta s)/2) • T)

noncomputable def sectorHalfDrift {ι : Type*} (S T : Matrix ι ι ℂ) (s : ℝ) :=
  (1/2:ℝ) • S + (s/(2*(1-s))) • T

private theorem factorDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℂ) (hST : Commute S T) (t s : ℝ) (hs : s<1) :
    HasDerivAt (backwardsFactor S T t) (-(sectorHalfDrift S T s*backwardsFactor S T t s)) s := by
  let a (r : ℝ) := (t-r)/2
  let b (r : ℝ) := (sectorEta t-sectorEta r)/2
  let X := exp (a s • S)
  let Y := exp (b s • T)
  have ha : HasDerivAt a (-1/2) s := by
    simpa [a] using ((hasDerivAt_id s).const_sub t).div_const 2
  have hb : HasDerivAt b (-(s/(1-s))/2) s := by
    simpa [b] using ((etaDerivative hs).const_sub (sectorEta t)).div_const 2
  have hX := (hasDerivAt_exp_smul_const' S (a s)).scomp s ha
  have hY := (hasDerivAt_exp_smul_const' T (b s)).scomp s hb
  have h := hX.mul hY
  have hc : X*T=T*X := ((hST.smul_left (a s)).exp_left).eq
  have hh : -(s/(1-s))/2 = -(s/(2*(1-s))) := by
    field_simp [show 1-s≠0 by linarith]
  change HasDerivAt _ (((-1/2:ℝ) • (S*X))*Y+X*((-(s/(1-s))/2) • (T*Y))) s at h
  apply h.congr_deriv
  change _ = -(((1/2:ℝ) • S+(s/(2*(1-s))) • T)*(X*Y))
  rw [hh,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← mul_assoc X T Y,hc,mul_assoc,mul_assoc]
  simp [neg_div,neg_smul,add_comm]

private theorem matrixEntryDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {t : ℝ} (hf : HasDerivAt f D t)
    (i j : ι) : HasDerivAt (fun s => f s i j) (D i j) t := by
  let e : Matrix ι ι ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact e.hasFDerivAt.comp_hasDerivAt t hf

private theorem productEntryDerivative {ι : Type*} [Fintype ι] {t : ℝ}
    {f g : ℝ → Matrix ι ι ℂ} {D V : Matrix ι ι ℂ}
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (D i j) t)
    (hg : ∀ i j, HasDerivAt (fun s => g s i j) (V i j) t) (i j : ι) :
    HasDerivAt (fun s => (f s*g s) i j) ((D*g t+f t*V) i j) t := by
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => (hf i k).mul (hg k j)
  simpa only [Matrix.mul_apply,Matrix.add_apply,Pi.mul_apply,Finset.sum_add_distrib] using hh

private theorem quadraticDerivative {ι : Type*} [Fintype ι] {t : ℝ}
    (x : ι → ℂ) {f : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (D i j) t) :
    HasDerivAt (fun s => sectorQuadratic x (f s)) (sectorQuadratic x D) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (hf i j).const_mul (star (x i)*x j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem factorSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℂ) (hS : Sᴴ=S) (hT : Tᴴ=T) (hst : Commute S T) (a b : ℝ) :
    (exp (a • S)*exp (b • T))ᴴ=exp (a • S)*exp (b • T) := by
  change star (exp (a • S)*exp (b • T))=_
  change star S=S at hS
  change star T=T at hT
  simp only [star_mul,star_exp,star_smul,star_trivial,hS,hT]
  exact (((hst.smul_left a).smul_right b).exp_left.exp_right).eq.symm

/-- 对易的自伴生成元和实际条目导数给出从 0 至 t 的指数比较。 -/
theorem sectorIntegrateComparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℂ) (hS : Sᴴ=S) (hT : Tᴴ=T) (hST : Commute S T)
    (L Ldot : ℝ → Matrix ι ι ℂ) (hd : ∀ s i j, HasDerivAt (fun r => L r i j) (Ldot s i j) s)
    (hflow : ∀ s, 0 ≤ s → s<1 → ∀ x, sectorQuadratic x
      (Ldot s-sectorHalfDrift S T s*L s-L s*sectorHalfDrift S T s) ≤ 0)
    (hz : ∀ x, sectorQuadratic x (L 0) ≤ sectorQuadratic x 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t<1) (x : ι → ℂ) :
    sectorQuadratic x (L t) ≤ sectorQuadratic x (exp (t • S+sectorEta t • T)) := by
  let C := backwardsFactor S T t
  let G := sectorHalfDrift S T
  let K (s : ℝ) := (C s)ᴴ*L s*C s
  let p (s : ℝ) := sectorQuadratic x (K s)
  let V (s : ℝ) := Ldot s-G s*L s-L s*G s
  have hp (s : ℝ) (hs : s<1) : HasDerivAt p (sectorQuadratic ((C s).mulVec x) (V s)) s := by
    let D := -(G s*C s)
    have hC : ∀ i j, HasDerivAt (fun r => C r i j) (D i j) s :=
      matrixEntryDerivative (factorDerivative S T hST t s hs)
    have ha : ∀ i j, HasDerivAt (fun r => (C r)ᴴ i j) (Dᴴ i j) s := fun i j =>
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hC j i)
    have hD := quadraticDerivative x (productEntryDerivative (productEntryDerivative ha (hd s)) hC)
    have hG : (G s)ᴴ=G s := by
      change star ((1/2:ℝ) • S+(s/(2*(1-s))) • T)=_
      change star S=S at hS
      change star T=T at hT
      simp only [star_add,star_smul,star_trivial,hS,hT]; rfl
    have he : (Dᴴ*L s+(C s)ᴴ*Ldot s)*C s+((C s)ᴴ*L s)*D=(C s)ᴴ*V s*C s := by
      simp only [D,V,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hG,add_mul,sub_mul,mul_sub,
        neg_mul,mul_neg,mul_assoc]
      abel
    rw [← sectorQuadraticCongruence (C s),← he]
    exact hD
  have hmono : AntitoneOn p (Set.Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun s => sectorQuadratic ((C s).mulVec x) (V s)) (convex_Icc _ _)
    · intro s hs
      exact (hp s (hs.2.trans_lt ht1)).continuousAt.continuousWithinAt
    · intro s hs
      exact (hp s ((interior_subset hs).2.trans_lt ht1)).hasDerivWithinAt
    · intro s hs
      exact hflow s (interior_subset hs).1 ((interior_subset hs).2.trans_lt ht1) _
  have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have htC : C t=1 := by simp [C,backwardsFactor]
  have h0η : sectorEta 0=0 := by simp [sectorEta]
  let Z := (t/2) • S+(sectorEta t/2) • T
  have h0C : C 0=exp Z := by
    simp only [C,backwardsFactor,h0η,sub_zero,Z]
    exact (exp_add_of_commute ((hST.smul_left _).smul_right _)).symm
  have hstar : (C 0)ᴴ=C 0 := factorSelfAdjoint S T hS hT hST _ _
  have he : (C 0)ᴴ*1*C 0=exp (t • S+sectorEta t • T) := by
    rw [hstar,h0C,mul_one,← exp_add_of_commute (Commute.refl Z)]
    congr 1
    dsimp [Z]
    rw [add_add_add_comm,← add_smul,← add_smul]
    congr 2 <;> ring
  change sectorQuadratic x ((C t)ᴴ*L t*C t) ≤ sectorQuadratic x ((C 0)ᴴ*L 0*C 0) at hle
  rw [htC,Matrix.conjTranspose_one,one_mul,mul_one,sectorQuadraticCongruence] at hle
  exact hle.trans ((hz _).trans_eq ((sectorQuadraticCongruence (C 0) 1 x).symm.trans (congrArg (sectorQuadratic x) he)))

end TKBounds
end

section
open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance restrictionMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance restrictionBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance restrictionCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance restrictionProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

private theorem generatorScale {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) (a : ℂ) :
    sectorGenerator h (a • B)=a • sectorGenerator h B := by
  classical
  apply Matrix.ext_of_mulVec_single; intro i
  rw [Matrix.smul_mulVec,sectorGeneratorAction,sectorGeneratorAction]
  funext I
  simp [tensorGenerator,Matrix.smul_apply,Finset.mul_sum,mul_assoc]

/-- 对真实酉轨道旋转求导，得到 Haar 框架与任一 Hermitian 生成元对易。 -/
theorem cyclicFrameCommutesGenerator {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (B : Mat d)
    (hB : star B=B) : Commute (sectorGenerator h B) (cyclicFlagFrame h) := by
  let Y := Complex.I • B
  have hY : star Y = -Y := by simp [Y,star_smul,hB]
  let W := flagRotation Y hY
  have h0 : (W 0:Mat d)=1 := by simp [W,flagRotation]
  have hm : HasDerivAt (fun s => (W s:Mat d)) Y 0 := by
    have hd := rightRotationDerivative Y hY 1 0
    simp only [one_mul] at hd
    change HasDerivAt (fun s => (W s:Mat d)) ((W 0:Mat d)*Y) 0 at hd
    simpa only [h0,one_mul] using hd
  have hc : Commute (sectorGenerator h Y) (cyclicFlagFrame h) := by
    apply sectorCommutesAtDerivative (fun s => flagTensorAction h (W s)) _ _
    · intro i j
      have hd (k l) : HasDerivAt (fun s => (W s:Mat d) k l) ((Y*(W 0:Mat d)) k l) 0 := by
        rw [h0,mul_one]
        exact (flagEntryCLM k l).hasFDerivAt.comp_hasDerivAt 0 hm
      simpa only [h0,flagTensorActionOne,mul_one] using
        sectorTensorActionDerivative h (fun s => (W s:Mat d)) Y 0 hd i j
    · exact fun s => cyclicFrameCommutes h (W s)
  have hs := hc.smul_left (-Complex.I)
  simpa only [Y,generatorScale,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using hs

/-- 第 40 行的逐槽生成元可限制到具体循环空间。 -/
theorem sectorGeneratorPreserves {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (B : Mat d)
    (hB : star B=B) (x : FlagIndices h → ℂ) (hx : x ∈ flagCyclicSpace h) :
    (sectorGenerator h B).mulVec x ∈ flagCyclicSpace h := by
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  let P := D • cyclicFlagFrame h
  have hc := (cyclicFrameCommutesGenerator h B hB).smul_right D
  have hx' : P.mulVec x=x := by rw [Matrix.smul_mulVec]; exact cyclicHaarResolution h x hx
  have he : (sectorGenerator h B).mulVec x=P.mulVec ((sectorGenerator h B).mulVec x) := by
    rw [Matrix.mulVec_mulVec,← hc.eq,← Matrix.mulVec_mulVec,hx']
  rw [he,Matrix.smul_mulVec]
  exact (flagCyclicSpace h).smul_mem _ (frameMapsIntoCyclicSpace h _)

/-- 整个实权 Haar 矩的值域位于同一个循环空间。 -/
theorem sectorMomentRange {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (g : FlagUnitary d → ℝ) (hg : Continuous g) (x : FlagIndices h → ℂ) :
    (sectorMoment h g).mulVec x ∈ flagCyclicSpace h := by
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  let H := flagCyclicSpace h
  let μ := flagHaar d
  let F := fun U : FlagUnitary d => (g U:ℂ) • (normalizedFlagProjector h U).mulVec x
  have hc : Continuous F := by
    apply continuous_pi; intro i
    exact (Complex.continuous_ofReal.comp hg).mul (continuous_finsetSum _ fun j _ =>
      (flagProjectorContinuous h i j).mul_const (x j))
  have hi := hc.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have hmem (U : FlagUnitary d) : F U ∈ H := by
    unfold F; rw [projectorAction]
    exact H.smul_mem _ (H.smul_mem _ (flagOrbitMem h U))
  have hm := (H.restrictScalars ℝ).convex.integral_mem H.closed_of_finiteDimensional
    (Filter.Eventually.of_forall hmem) hi
  suffices he : (sectorMoment h g).mulVec x=D • ∫ U, F U ∂μ by rw [he]; exact H.smul_mem _ hm
  funext i
  let e : (FlagIndices h → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have he : (∫ U, F U i ∂μ)=(∫ U, F U ∂μ) i := e.integral_comp_comm hi
  change (∑ j, sectorMoment h g i j*x j)=D*(∫ U, F U ∂μ) i
  rw [← he]
  change _=D*∫ U : FlagUnitary d, (g U:ℂ)*(∑ j, normalizedFlagProjector h U i j*x j) ∂μ
  simp_rw [Finset.mul_sum,← mul_assoc (g _:ℂ)]
  rw [integral_finsetSum (μ:=μ) (f:=fun j (U : FlagUnitary d) =>
    (g U:ℂ)*normalizedFlagProjector h U i j*x j) Finset.univ (fun j _ =>
    (((Complex.continuous_ofReal.comp hg).mul (flagProjectorContinuous h i j)).mul_const (x j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_mul_const]
  simp only [sectorMoment,D,μ,mul_assoc]

end TKBounds
end

section
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder
open NormedSpace
namespace TKBounds

private theorem driftScalar (v a a' b b' l m k : ℝ)
    (h : v ≤ (a+a')/2+m*(b+b'+2*k*l)) :
    v-(1/2*a+m*(b+k*l))-(1/2*a'+m*(b'+k*l)) ≤ 0 := by linarith only [h]

/-- 在明确构造的循环最高权模型上，对所有环境测试向量成立的算子 MGF。 -/
theorem cyclicSectorOperatorMGF {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d)
    (hA : star A=A) (hbound : ‖A‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (ht1 : t<1)
    (x : FlagIndices h → ℂ) :
    let kF := ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re
    sectorQuadratic x (sectorMGF h A t) ≤ sectorQuadratic x
      (exp (t • sectorGenerator h A+sectorEta t • (sectorGenerator h (A*A)+kF • 1))) := by
  classical
  let S := sectorGenerator h A
  let B := sectorGenerator h (A*A)
  let kF := ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re
  let T := B+kF • (1:Matrix (FlagIndices h) (FlagIndices h) ℂ)
  have hB : star (A*A)=A*A := by simp [star_mul,hA]
  have hS : Sᴴ=S := sectorGeneratorSelfAdjoint h A hA
  have hT : Tᴴ=T := by
    change star (B+kF • (1:Matrix (FlagIndices h) (FlagIndices h) ℂ))=_
    have hs : star B=B := sectorGeneratorSelfAdjoint h (A*A) hB
    simp only [star_add,star_smul,star_trivial,star_one,hs]; rfl
  have hc : Commute S B := sectorGeneratorsCommute h A (A*A) (by change A*(A*A)=A*A*A; rw [mul_assoc])
  have hST : Commute S T := hc.add_right ((Commute.one_right S).smul_right kF)
  apply sectorIntegrateComparison S T hS hT hST (sectorMGF h A) (sectorMGFDerivative h A)
    (sectorMGFEntryDerivative h A) _ (sectorMGFZeroQuadratic h A) t ht ht1 x
  intro s hs hs1 y
  have bound := sectorMGFDifferentialBound h A hA hbound hs hs1 y
  dsimp only at bound
  simp only [sectorQuadraticAdd] at bound
  rw [mul_assoc (2:ℝ) ((positiveRows (rowsOfColumns h)).card:ℝ)] at bound
  simp only [sectorHalfDrift,T,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    sectorQuadraticSub,sectorQuadraticAdd,sectorQuadraticScale]
  simpa only [mul_add,S,B] using driftScalar _ _ _ _ _ _ _ kF bound

/-- 论文的 Löwner 结论。指数矩与指数上界之差是 mathlib 的正半定矩阵。 -/
theorem cyclicSectorMGFPosSemidef {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d)
    (hA : star A=A) (hbound : ‖A‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (ht1 : t<1) :
    let kF := ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re
    (exp (t • sectorGenerator h A+sectorEta t • (sectorGenerator h (A*A)+kF • 1))-
      sectorMGF h A t).PosSemidef := by
  classical
  let kF := ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re
  let W := t • sectorGenerator h A+sectorEta t • (sectorGenerator h (A*A)+kF • 1)
  let V := exp W-sectorMGF h A t
  have hS : star (sectorGenerator h A)=sectorGenerator h A := sectorGeneratorSelfAdjoint h A hA
  have hB : star (sectorGenerator h (A*A))=sectorGenerator h (A*A) :=
    sectorGeneratorSelfAdjoint h _ (by simp [star_mul,hA])
  have hW : star W=W := by simp only [W,star_add,star_smul,star_trivial,hS,hB,star_one]
  have hHerm : V.IsHermitian := by
    apply Matrix.IsHermitian.sub _ (sectorMomentSelfAdjoint h _)
    change star (exp W)=exp W
    rw [star_exp,hW]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro x
  apply Complex.nonneg_iff.mpr
  constructor
  · have hp := sub_nonneg.mpr (cyclicSectorOperatorMGF h A hA hbound t ht ht1 x)
    change 0 ≤ sectorQuadratic x (exp W)-sectorQuadratic x (sectorMGF h A t) at hp
    rwa [← sectorQuadraticSub,sectorQuadraticDot] at hp
  · have hh := congrArg Complex.im (hHerm.star_dotProduct_mulVec_comm x x)
    change -(dotProduct (star x) (V.mulVec x)).im=(dotProduct (star x) (V.mulVec x)).im at hh
    linarith only [hh]

end TKBounds
end
