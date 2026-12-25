import Papers.TrimmedKeyl487.CartanBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Moments.SubGaussian

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace TKBounds

noncomputable def cartanLiftShort {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (M : Matrix (FlagIndices (shortHeights h e)) (FlagIndices (shortHeights h e)) ℂ) :
    Matrix (FlagIndices h) (FlagIndices h) ℂ :=
  (M ⊗ₖ (1:Matrix (FlagIndices (longHeights h e)) (FlagIndices (longHeights h e)) ℂ)).submatrix
    (cartanIndices h e) (cartanIndices h e)

theorem cartanLiftQuadratic {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (M : Matrix (FlagIndices (shortHeights h e)) (FlagIndices (shortHeights h e)) ℂ) (x : FlagIndices h → ℂ) :
    sectorQuadratic x (cartanLiftShort h e M) =
      sectorQuadratic (fun j => x ((cartanIndices h e).symm j)) (M ⊗ₖ 1) := by
  let V := cartanIndices h e
  have he : Matrix.reindex V V (cartanLiftShort h e M)=M ⊗ₖ 1 := by
    ext i j
    change (M ⊗ₖ 1) (V (V.symm i)) (V (V.symm j))=_
    simp
  rw [← he]
  exact (cartanReindexQuadratic V x _).symm

private theorem atBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (j : ι) :
    sectorQuadratic (Pi.single j 1) K=(K j j).re := by
  rw [sectorQuadraticDot,Matrix.mulVec_single_one]
  simp [dotProduct,Pi.single_apply,ite_mul]

theorem cartanTraceColumns {ι : Type*} [Fintype ι] [DecidableEq ι] (C K : Matrix ι ι ℂ) :
    ((C*Cᴴ)*K).trace.re=∑ j, sectorQuadratic (C.col j) K := by
  rw [← Matrix.trace_mul_cycle Cᴴ K C,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((Cᴴ*K*C) j j).re = _
  rw [← atBasis (Cᴴ*K*C) j,sectorQuadraticCongruence,Matrix.mulVec_single_one]

/-- 正半定的任意未归一化块保留向量二次型的比较。 -/
theorem cartanMixedTraceOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hw : W.PosSemidef) (K L : Matrix ι ι ℂ) (a : ℝ)
    (hq : ∀ x, sectorQuadratic x K≤a*sectorQuadratic x L) :
    (W*K).trace.re≤a*(W*L).trace.re := by
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.nonneg
  have he : W=Yᴴ*(Yᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]; exact hy
  rw [he,cartanTraceColumns,cartanTraceColumns,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hq _

noncomputable def cartanBlockDensity {d l m n : ℕ} (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (σ : Matrix (FlagIndices h) (FlagIndices h) ℂ) (U : FlagUnitary d) : ℝ :=
  (Module.finrank ℂ (flagCyclicSpace (shortHeights h e)):ℝ)*
    (σ*cartanLiftShort h e (normalizedFlagProjector (shortHeights h e) U)).trace.re

theorem cartanDensityNonneg {d l m n : ℕ} (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (σ : Matrix (FlagIndices h) (FlagIndices h) ℂ) (hσ : σ.PosSemidef) (U : FlagUnitary d) :
    0≤cartanBlockDensity h e σ U := by
  let P := normalizedFlagProjector (shortHeights h e) U
  have hp : P.PosSemidef := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self P
    obtain ⟨hs,hi,_⟩ := normalizedFlagProjection (shortHeights h e) U
    change Pᴴ=P at hs
    change P*P=P at hi
    rwa [hs,hi] at hp
  have hl : (cartanLiftShort h e P).PosSemidef := (hp.kronecker Matrix.PosSemidef.one).submatrix _
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  have he : σ=Yᴴ*(Yᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]; exact hy
  apply mul_nonneg (Nat.cast_nonneg _)
  rw [he,cartanTraceColumns]
  exact Finset.sum_nonneg fun j _ => by
    rw [sectorQuadraticDot]
    exact (Complex.nonneg_iff.mp (hl.dotProduct_mulVec_nonneg _)).1

end TKBounds
end

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace TKBounds

noncomputable local instance blockMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance blockBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance blockCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance blockProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

/-- 对任意连续实权重，完整块的 Born 积分恰是提升后的短列 Haar 矩的迹。 -/
theorem cartanBlockMoment {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (σ : Matrix (FlagIndices h) (FlagIndices h) ℂ) (g : FlagUnitary d → ℝ) (hg : Continuous g) :
    (∫ U : FlagUnitary d, g U*cartanBlockDensity h e σ U ∂flagHaar d) =
      (σ*cartanLiftShort h e (sectorMoment (shortHeights h e) g)).trace.re := by
  let V := cartanIndices h e
  let hs := shortHeights h e
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace hs)
  let Iₗ := (1:Matrix (FlagIndices (longHeights h e)) (FlagIndices (longHeights h e)) ℂ)
  let P (i j : FlagIndices h) (U : FlagUnitary d) := normalizedFlagProjector hs U (V j).1 (V i).1
  let b (i j : FlagIndices h) (U : FlagUnitary d) := σ i j*(P i j U*Iₗ (V j).2 (V i).2)
  let S (U : FlagUnitary d) := ∑ i, ∑ j, b i j U
  let a (i j : FlagIndices h) (U : FlagUnitary d) :=
    (σ i j*D*Iₗ (V j).2 (V i).2)*((g U:ℂ)*P i j U)
  have hb (i j) : Continuous (b i j) := continuous_const.mul ((flagProjectorContinuous hs _ _).mul_const _)
  have hc (i j) : Continuous (a i j) := continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul
    (flagProjectorContinuous hs _ _))
  have hS : Continuous S := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hb i j
  have hint := (((Complex.continuous_ofReal.comp hg).mul_const D).mul hS).integrable_of_hasCompactSupport
    (μ:=flagHaar d) (HasCompactSupport.of_compactSpace _)
  have he : (σ*cartanLiftShort h e (sectorMoment hs g)).trace =
      ∫ U : FlagUnitary d, (g U:ℂ)*D*S U ∂flagHaar d := by
    calc
      _ = ∑ i, ∑ j, ∫ U : FlagUnitary d, a i j U ∂flagHaar d := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        change σ i j*((D*∫ U, (g U:ℂ)*P i j U ∂flagHaar d)*Iₗ (V j).2 (V i).2)=_
        rw [show (∫ U, a i j U ∂flagHaar d)=(σ i j*D*Iₗ (V j).2 (V i).2)*
          ∫ U, (g U:ℂ)*P i j U ∂flagHaar d from integral_const_mul _ _]
        ring
      _ = ∫ U, ∑ i, ∑ j, a i j U ∂flagHaar d := by
        rw [integral_finsetSum Finset.univ (fun i _ => (continuous_finsetSum _ fun j _ => hc i j
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        apply Finset.sum_congr rfl; intro i _
        exact (integral_finsetSum Finset.univ (fun j _ => (hc i j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).symm
      _ = _ := by
        apply integral_congr_ae; filter_upwards with U
        simp only [S,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        dsimp only [a,b]; ring
  calc
    _ = ∫ U : FlagUnitary d, ((g U:ℂ)*D*S U).re ∂flagHaar d := by
      apply integral_congr_ae; filter_upwards with U
      change g U*((Module.finrank ℂ (flagCyclicSpace hs):ℝ)*(S U).re)=_
      simp [D,Complex.mul_re,mul_assoc]
    _ = (∫ U : FlagUnitary d, (g U:ℂ)*D*S U ∂flagHaar d).re := Complex.reCLM.integral_comp_comm hint
    _ = _ := congrArg Complex.re he.symm

/-- 每个真实未归一化混合块的指数积分。被丢弃的 J 在标量代价中只出现一次。 -/
theorem mixedSingleShapeFlagMGF {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1))
    (e : Fin m ⊕ Fin n ≃ Fin l) (σ : Matrix (FlagIndices h) (FlagIndices h) ℂ) (hσ : σ.PosSemidef)
    (A : Mat d) (hA : star A=A) (hn : ‖A‖≤1) (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    let hs := shortHeights h e
    let J : ℝ := ∑ b, ((longHeights h e b).val:ℝ)
    let N : ℝ := ∑ b, ((h b).val:ℝ)
    let kF := ((positiveRows (rowsOfColumns hs)).card:ℝ)*(Matrix.trace (A*A)).re
    (∫ U : FlagUnitary d, Real.exp (t*sectorRead hs A U)*cartanBlockDensity h e σ U ∂flagHaar d) ≤
      Real.exp (t*J+sectorEta t*(N+kF))*(σ*exp (t • sectorGenerator h A)).trace.re := by
  dsimp only
  rw [cartanBlockMoment h e σ (fun U => Real.exp (t*sectorRead (shortHeights h e) A U))
    (Real.continuous_exp.comp (continuous_const.mul (sectorReadContinuous (shortHeights h e) A)))]
  apply cartanMixedTraceOrder σ hσ
  intro x
  rw [cartanLiftQuadratic]
  exact singleShapeFlagMGF h e A hA hn t ht ht1 x

end TKBounds
end

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace TKBounds

noncomputable local instance blockMassMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance blockMassBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩

private theorem shortSliceMem {d m n : ℕ} (hs : Fin m → Fin (d+1)) (hl : Fin n → Fin (d+1))
    (z : FlagIndices hs × FlagIndices hl → ℂ) (hz : z∈cartanTensorRange hs hl) (b : FlagIndices hl) :
    (fun i => z (i,b))∈flagCyclicSpace hs := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,y,_,rfl⟩ := hv
    have he : (fun i => x i*y b)=y b • x := funext fun i => mul_comm _ _
    rw [he]; exact (flagCyclicSpace hs).smul_mem (y b) hx
  | zero => exact (flagCyclicSpace hs).zero_mem
  | add x y _ _ hx hy => exact (flagCyclicSpace hs).add_mem hx hy
  | smul a x _ hx => exact (flagCyclicSpace hs).smul_mem a hx

/-- 提升的短列恒等分解作用在 λ 循环空间上是恒等。 -/
theorem cartanShortResolution {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (x : FlagIndices h → ℂ) (hx : x∈flagCyclicSpace h) :
    (cartanLiftShort h e (sectorMoment (shortHeights h e) (fun _ => 1))).mulVec x=x := by
  let V := cartanIndices h e
  let hs := shortHeights h e
  let hl := longHeights h e
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace hs)
  let M := sectorMoment hs (fun _ => 1)
  let y := x ∘ V.symm
  have hf : M=D • cyclicFlagFrame hs := by
    ext i j; simp [M,D,sectorMoment,cyclicFlagFrame]
  have hslice (b : FlagIndices hl) : M.mulVec (fun i => y (i,b))=fun i => y (i,b) := by
    rw [hf,Matrix.smul_mulVec]
    exact cyclicHaarResolution hs _ (shortSliceMem hs hl y (cartanCyclicImage h e x hx) b)
  change ((M ⊗ₖ (1:Matrix (FlagIndices hl) (FlagIndices hl) ℂ)).submatrix V V).mulVec x=x
  rw [Matrix.submatrix_mulVec_equiv _ _ _ V]
  funext i
  have hsimp (a : FlagIndices hs) (b : FlagIndices hl) :
      (M ⊗ₖ (1:Matrix (FlagIndices hl) (FlagIndices hl) ℂ)).mulVec y (a,b) =
        M.mulVec (fun j => y (j,b)) a := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,Finset.sum_ite_eq]
  change (M ⊗ₖ (1:Matrix (FlagIndices hl) (FlagIndices hl) ℂ)).mulVec y ((V i).1,(V i).2)=x i
  rw [hsimp,hslice]
  simp [y,V]

/-- 原空间内的任意正块保留其原始质量。证明事实上只需要各列属于这个空间。 -/
theorem cartanBlockMass {d l m n : ℕ} [NeZero d] (h : Fin l → Fin (d+1)) (e : Fin m ⊕ Fin n ≃ Fin l)
    (σ : Matrix (FlagIndices h) (FlagIndices h) ℂ) (hsupp : ∀ i, σ.col i∈flagCyclicSpace h) :
    (∫ U : FlagUnitary d, cartanBlockDensity h e σ U ∂flagHaar d)=σ.trace.re := by
  let B := cartanLiftShort h e (sectorMoment (shortHeights h e) (fun _ => 1))
  have he : B*σ=σ := by
    ext i j
    exact congrFun (cartanShortResolution h e (σ.col j) (hsupp j)) i
  have hm := cartanBlockMoment h e σ (fun _ => 1) continuous_const
  simp only [one_mul] at hm
  change _=(σ*B).trace.re at hm
  rwa [Matrix.trace_mul_comm,he] at hm

end TKBounds
end

section
open MeasureTheory ProbabilityTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
namespace TKBounds

noncomputable local instance onebodyRatAlg {d : ℕ} : NormedAlgebra ℚ (Mat d) := .restrictScalars ℚ ℂ _
noncomputable local instance onebodyRealAlg {d : ℕ} : NormedAlgebra ℝ (Mat d) := .restrictScalars ℝ ℂ _

private theorem atomicHoeffding {d : ℕ} (w a : Fin d → ℝ) (hw : ∀ i, 0≤w i)
    (hs : ∑ i, w i=1) (ha : ∀ i, |a i|≤1) (t : ℝ) :
    (∑ i, w i*Real.exp (t*a i))≤Real.exp (t*(∑ i, w i*a i)+t^2/2) := by
  let μ : Measure (Fin d) := ∑ i, (ENNReal.ofReal (w i)) • Measure.dirac i
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]
  have integralFormula (f : Fin d → ℝ) : (∫ i, f i ∂μ)=∑ i, w i*f i := by
    rw [show μ=∑ i, (ENNReal.ofReal (w i)) • Measure.dirac i from rfl,
      integral_finsetSum_measure (fun i _ => (integrable_dirac (f:=f) (a:=i) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure,ENNReal.toReal_ofReal (hw _),integral_dirac,smul_eq_mul]
  have hg := hasSubgaussianMGF_of_mem_Icc (μ:=μ) (a:=(-1:ℝ)) (b:=1)
    ((measurable_of_finite a).aemeasurable) (Filter.Eventually.of_forall fun i => abs_le.mp (ha i))
  have he := hg.mgf_le t
  rw [mgf,integralFormula,integralFormula] at he
  norm_num at he
  let m := ∑ i, w i*a i
  calc
    _ = Real.exp (t*m)*∑ i, w i*Real.exp (t*(a i-m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [mul_left_comm,← Real.exp_add]
      congr 2; ring
    _ ≤ Real.exp (t*m)*Real.exp (t^2/2) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

private theorem spectralExp {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (t : ℝ) :
    let U : Mat d := hA.eigenvectorUnitary
    exp (t • A)=U*Matrix.diagonal (fun i => (Real.exp (t*hA.eigenvalues i):ℂ))*Uᴴ := by
  let U := hA.eigenvectorUnitary
  let u := Unitary.toUnits U
  let a := hA.eigenvalues
  let v (i : Fin d) : ℂ := (t*a i:ℝ)
  have he : t • A=(u:Mat d)*Matrix.diagonal v*(↑u⁻¹:Mat d) := by
    have hd : A=(u:Mat d)*Matrix.diagonal (fun i => (a i:ℂ))*(↑u⁻¹:Mat d) := hA.spectral_theorem
    have hdv : t • Matrix.diagonal (fun i => (a i:ℂ))=Matrix.diagonal v := by
      rw [← Matrix.diagonal_smul]
      apply congrArg Matrix.diagonal
      funext i; simp [v,Complex.real_smul]
    rw [hd,← Matrix.smul_mul,← Matrix.mul_smul,hdv]
  have hdcont : Continuous (Matrix.diagonalRingHom (Fin d) ℂ) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun x : Fin d → ℂ => Matrix.diagonal x i j)
    by_cases h : i=j
    · subst j; simpa using (continuous_apply i : Continuous (fun x : Fin d → ℂ => x i))
    · simpa [Matrix.diagonal,h] using (continuous_const : Continuous (fun _ : Fin d → ℂ => (0:ℂ)))
  have diagonalExp : Matrix.diagonal (exp v) = exp (Matrix.diagonal v) := map_exp (Matrix.diagonalRingHom (Fin d) ℂ) hdcont v
  rw [he,exp_units_conj,← diagonalExp]
  have hv : exp v=fun i => (Real.exp (t*a i):ℂ) := by
    funext i; rw [Pi.exp_def]
    exact (congrFun Complex.exp_eq_exp_ℂ _).symm.trans (Complex.ofReal_exp _).symm
  rw [hv]
  rfl

/-- 单体谱 Hoeffding 界，对所有正半定迹一输入及全部实 t 成立。 -/
theorem oneBodyTraceHoeffding {d : ℕ} [NeZero d] (ρ A : Mat d) (hρ : ρ.PosSemidef)
    (htr : ρ.trace=1) (hA : star A=A) (hn : ‖A‖≤1) (t : ℝ) :
    (ρ*exp (t • A)).trace.re ≤ Real.exp (t*(ρ*A).trace.re+t^2/2) := by
  have hH : A.IsHermitian := hA
  let a := hH.eigenvalues
  let U : Mat d := hH.eigenvectorUnitary
  let S := Uᴴ*ρ*U
  let w (i : Fin d) := (S i i).re
  have hS : S.PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hw (i : Fin d) : 0≤w i := (Complex.nonneg_iff.mp (hS.diag_nonneg (i:=i))).1
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hs : ∑ i, w i=1 := by
    have ht : S.trace=1 := by rw [show S=Uᴴ*ρ*U from rfl,Matrix.trace_mul_cycle,hU,one_mul,htr]
    simpa only [w,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using congrArg Complex.re ht
  have ha (i : Fin d) : |a i|≤1 :=
    (Real.norm_eq_abs (a i) ▸ spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)).trans hn
  have moments (f : Fin d → ℝ) : (ρ*(U*Matrix.diagonal (fun i => (f i:ℂ))*Uᴴ)).trace.re=∑ i, w i*f i := by
    let D := Matrix.diagonal (fun i => (f i:ℂ))
    have hc : (ρ*(U*D*Uᴴ)).trace=(S*D).trace := by
      rw [← Matrix.mul_assoc ρ (U*D) Uᴴ,Matrix.trace_mul_cycle]
      simp only [S,Matrix.mul_assoc]
    change (ρ*(U*D*Uᴴ)).trace.re=_
    rw [hc,Matrix.trace,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    change ((S*Matrix.diagonal (fun i => (f i:ℂ))) i i).re=_
    simp [Matrix.mul_diagonal,w,Complex.mul_re]
  have hmean : (ρ*A).trace.re=∑ i, w i*a i := by
    have hd : A=U*Matrix.diagonal (fun i => (a i:ℂ))*Uᴴ := hH.spectral_theorem
    calc _ = (ρ*(U*Matrix.diagonal (fun i => (a i:ℂ))*Uᴴ)).trace.re := congrArg (fun B => (ρ*B).trace.re) hd
         _ = _ := moments a
  rw [spectralExp A hH t,moments,hmean]
  exact atomicHoeffding w a hw hs ha t

end TKBounds
end
