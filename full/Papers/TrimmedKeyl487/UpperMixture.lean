import Papers.TrimmedKeyl487.Report
import Papers.TrimmedKeyl487.UpperBudget

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TKBounds

noncomputable local instance shapeRatAlg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

/-- 第 128 行的 h(t) 估计，包含两个端点。 -/
theorem sectorEtaSmall {t : ℝ} (ht : 0≤t) (hh : t≤1/2) : 0≤sectorEta t ∧ sectorEta t≤t^2 := by
  have h0 := Real.log_le_sub_one_of_pos (by linarith : 0<1-t)
  refine ⟨by unfold sectorEta; linarith,?_⟩
  let f (s : ℝ) := s^2+s+Real.log (1-s)
  let g (s : ℝ) := 2*s+1-1/(1-s)
  have hd (s : ℝ) (hs : s<1) : HasDerivAt f (g s) s := by
    have hd := (((hasDerivAt_id s).pow 2).add (hasDerivAt_id s)).add
      (((hasDerivAt_id s).const_sub 1).log (by linarith : 1-s≠0))
    apply hd.congr_deriv
    simp [g]; ring
  have hm : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc _ _)
    · intro s hs; exact (hd s (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro s hs; exact (hd s (by linarith [(interior_subset hs).2])).hasDerivWithinAt
    · intro s hs
      obtain ⟨hs0,hst⟩ := interior_subset hs
      change 0≤2*s+1-1/(1-s)
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by linarith : 0<1-s)).mpr
      nlinarith [mul_nonneg hs0 (show 0≤1-2*s by linarith)]
  have hv := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [f,zero_pow (by decide : 2≠0),zero_add,sub_zero,Real.log_one] at hv
  unfold sectorEta; linarith

theorem cartanPositiveTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (σ M : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (hM : M.PosSemidef) : 0≤(σ*M).trace.re := by
  obtain ⟨Y,hh⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  have he : σ=Yᴴ*(Yᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]; exact hh
  rw [he,cartanTraceColumns]
  apply Finset.sum_nonneg; intro j _
  rw [sectorQuadraticDot]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg _)).1

theorem cartanExpPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hs : star H=H)
    (t : ℝ) : (exp (t • H)).PosSemidef := by
  let X := (t/2) • H
  have hX : (exp X)ᴴ=exp X := by change star (exp ((t/2) • H))=_; rw [star_exp,star_smul,star_trivial,hs]
  have he : X+X=t • H := by dsimp only [X]; rw [← add_smul]; congr 1; ring
  have p := Matrix.posSemidef_conjTranspose_mul_self (exp X)
  rwa [hX,← exp_add_of_commute (Commute.refl X),he] at p

end TKBounds
end

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace TKBounds

noncomputable local instance mixMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance mixBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩

structure CartanBlock (d : ℕ) where
  columns : ℕ
  heights : Fin columns → Fin (d+1)
  ordered : Antitone heights
  state : Matrix (FlagIndices heights) (FlagIndices heights) ℂ
  positive : state.PosSemidef

def CartanBlock.boxes {d : ℕ} (b : CartanBlock d) := ∑ j, (b.heights j).val
noncomputable def CartanBlock.rows {d : ℕ} (b : CartanBlock d) := (positiveRows (rowsOfColumns b.heights)).card
noncomputable def CartanBlock.discarded {d : ℕ} (b : CartanBlock d) (K : ℕ) :=
  ∑ j, (longHeights b.heights (TrimmedKeyl487.cutOrder b.heights K) j).val
noncomputable def CartanBlock.shortRows {d : ℕ} (b : CartanBlock d) (K : ℕ) :=
  (positiveRows (rowsOfColumns (shortHeights b.heights (TrimmedKeyl487.cutOrder b.heights K)))).card
noncomputable def CartanBlock.weight {d : ℕ} (b : CartanBlock d) (K : ℕ) :=
  cartanBlockDensity b.heights (TrimmedKeyl487.cutOrder b.heights K) b.state
noncomputable def CartanBlock.readout {d : ℕ} (b : CartanBlock d) (K : ℕ) (A : Mat d) :=
  sectorRead (shortHeights b.heights (TrimmedKeyl487.cutOrder b.heights K)) A
noncomputable def CartanBlock.fullTrace {d : ℕ} (b : CartanBlock d) (A : Mat d) (t : ℝ) :=
  (b.state*exp (t • sectorGenerator b.heights A)).trace.re

theorem trimmedBlockEstimate {d : ℕ} [NeZero d] (b : CartanBlock d) (K : ℕ) (A : Mat d)
    (hA : star A=A) (hn : ‖A‖≤1) (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    (∫ U : FlagUnitary d, Real.exp (t*b.readout K A U)*b.weight K U ∂flagHaar d) ≤
      Real.exp (t*b.discarded K+sectorEta t*(b.boxes+b.shortRows K*(A*A).trace.re))*b.fullTrace A t := by
  simpa only [CartanBlock.discarded,CartanBlock.boxes,CartanBlock.shortRows,CartanBlock.fullTrace,
    CartanBlock.readout,CartanBlock.weight,Nat.cast_sum] using
    mixedSingleShapeFlagMGF b.heights (TrimmedKeyl487.cutOrder b.heights K) b.state b.positive A hA hn t ht ht1

/-- 第 130–134 行。截断保留未归一化的好形状，中心化使用同一个单体态。
    对有限正块仅要求真实的槽数、秩支撑和完整块迹识别。 -/
theorem cartanTruncatedBlockSum {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] (b : ι → CartanBlock d)
    (N K r : ℕ) (hsize : ∀ i, (b i).boxes=N) (hrank : ∀ i, (b i).state≠0 → (b i).rows≤r)
    (ρ A : Mat d) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (hA : star A=A) (hn : ‖A‖≤1)
    (t x : ℝ) (ht : 0≤t) (ht1 : t≤1/2)
    (htrace : (∑ i, (b i).fullTrace A t) = (ρ*exp (t • A)).trace.re^N) :
    let q : ℝ := min K r
    let good := Finset.univ.filter (fun i => ((b i).discarded K:ℝ)≤N*x/4)
    (∑ i ∈ good, ∫ U : FlagUnitary d,
      Real.exp (t*((b i).readout K A U-N*(ρ*A).trace.re))*(b i).weight K U ∂flagHaar d) ≤
        Real.exp (t*N*x/4+(3*N/2+q*(A*A).trace.re)*t^2) := by
  classical
  let q : ℝ := min K r
  let F := (A*A).trace.re
  let mean := (ρ*A).trace.re
  let G := Finset.univ.filter (fun i => ((b i).discarded K:ℝ)≤N*x/4)
  let C := Real.exp (t*N*x/4+t^2*(N+q*F)-t*N*mean)
  have hF : 0≤F := by
    have hps := Matrix.posSemidef_conjTranspose_mul_self A
    change Aᴴ=A at hA
    rw [hA] at hps
    exact (Complex.nonneg_iff.mp hps.trace_nonneg).1
  have hpos (i : ι) : 0≤(b i).fullTrace A t :=
    cartanPositiveTrace _ _ (b i).positive (cartanExpPositive _ (sectorGeneratorSelfAdjoint _ _ hA) t)
  have hi (i : ι) (hh : i∈G) :
      (∫ U : FlagUnitary d, Real.exp (t*((b i).readout K A U-N*mean))*(b i).weight K U ∂flagHaar d)
      ≤ C*(b i).fullTrace A t := by
    by_cases hz : (b i).state=0
    · simp [CartanBlock.weight,cartanBlockDensity,CartanBlock.fullTrace,hz]
    have hk : ((b i).shortRows K:ℝ)≤q := by
      dsimp only [q,CartanBlock.shortRows]
      exact_mod_cast (TrimmedKeyl487.trimmedRowBound (b i).heights (b i).ordered K).trans (min_le_min_left K (hrank i hz))
    have hJ := (Finset.mem_filter.mp hh).2
    have he := sectorEtaSmall ht ht1
    have hNF : (0:ℝ)≤N+(b i).shortRows K*F := add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hF)
    have hbudget : sectorEta t*(N+(b i).shortRows K*F) ≤ t^2*(N+q*F) :=
      (mul_le_mul_of_nonneg_right he.2 hNF).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hk hF) _) (sq_nonneg _))
    have hb := trimmedBlockEstimate (b i) K A hA hn t ht (by linarith)
    rw [hsize] at hb
    let c := Real.exp (-(t*N*mean))
    have factor (U : FlagUnitary d) : Real.exp (t*((b i).readout K A U-N*mean))*(b i).weight K U =
        c*(Real.exp (t*(b i).readout K A U)*(b i).weight K U) := by
      dsimp only [c]; rw [← mul_assoc,← Real.exp_add]; congr 2; ring
    simp_rw [factor]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hpos i)
    dsimp only [C,c]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change ((b i).discarded K:ℝ)≤N*x/4 at hJ
    linarith only [hbudget,mul_le_mul_of_nonneg_left hJ ht]
  have hpow := pow_le_pow_left₀ (cartanPositiveTrace ρ _ hρ (cartanExpPositive A hA t))
    (oneBodyTraceHoeffding ρ A hρ htr hA hn t) N
  change (∑ i ∈ G, _) ≤ _
  calc
    _ ≤ ∑ i ∈ G, C*(b i).fullTrace A t := Finset.sum_le_sum hi
    _ = C*∑ i ∈ G, (b i).fullTrace A t := (Finset.mul_sum ..).symm
    _ ≤ C*∑ i, (b i).fullTrace A t := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hpos i) (Real.exp_pos _).le
    _ ≤ C*(Real.exp (t*mean+t^2/2))^N := by rw [htrace]; exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = _ := by
      dsimp only [C,mean,q,F]
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1; ring

end TKBounds
end

section
open MeasureTheory NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace TKBounds

noncomputable local instance jointMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance jointBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance jointCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance jointProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

theorem cartanWeightContinuous {d : ℕ} (b : CartanBlock d) (K : ℕ) : Continuous (b.weight K) := by
  let e := TrimmedKeyl487.cutOrder b.heights K
  let V := cartanIndices b.heights e
  let hs := shortHeights b.heights e
  let Iₗ := (1:Matrix (FlagIndices (longHeights b.heights e)) (FlagIndices (longHeights b.heights e)) ℂ)
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  apply continuous_finsetSum _; intro i _
  apply continuous_finsetSum _; intro j _
  exact continuous_const.mul ((flagProjectorContinuous hs (V j).1 (V i).1).mul_const (Iₗ (V j).2 (V i).2))

noncomputable def CartanBlock.flagMeasure {d : ℕ} [NeZero d] (b : CartanBlock d) (K : ℕ) : Measure (FlagUnitary d) :=
  (flagHaar d).withDensity fun U => ENNReal.ofReal (b.weight K U)

noncomputable def cartanJointLaw {ι : Type*} [Fintype ι] [MeasurableSpace ι] {d : ℕ} [NeZero d]
    (b : ι → CartanBlock d) (K : ℕ) : Measure (ι × FlagUnitary d) :=
  ∑ i, ((b i).flagMeasure K).map (Prod.mk i)

theorem cartanJointIntegral {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {d : ℕ} [NeZero d] (b : ι → CartanBlock d) (K : ℕ) (g : ι × FlagUnitary d → ℝ)
    (hg : ∀ i, Continuous (fun U => g (i,U))) :
    Integrable g (cartanJointLaw b K) ∧ (∫ z, g z ∂cartanJointLaw b K)=
      ∑ i, ∫ U : FlagUnitary d, g (i,U)*(b i).weight K U ∂flagHaar d := by
  have hpos (i) (U : FlagUnitary d) : 0≤(b i).weight K U := cartanDensityNonneg _ _ _ (b i).positive _
  have hmeas (i) : Measurable (fun U => ENNReal.ofReal ((b i).weight K U)) :=
    ENNReal.continuous_ofReal.measurable.comp (cartanWeightContinuous (b i) K).measurable
  have hint (i) : Integrable g (((b i).flagMeasure K).map (Prod.mk i)) := by
    rw [(measurableEmbedding_prodMk_left i).integrable_map_iff]
    apply (integrable_withDensity_iff_integrable_smul' (hmeas i) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simp only [ENNReal.toReal_ofReal (hpos i _),smul_eq_mul,Function.comp_apply]
    exact ((cartanWeightContinuous (b i) K).mul (hg i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨integrable_finsetSum_measure.mpr (fun i _ => hint i),by
    rw [cartanJointLaw,integral_finsetSum_measure (fun i _ => hint i)]
    apply Finset.sum_congr rfl; intro i _
    rw [(measurableEmbedding_prodMk_left i).integral_map,CartanBlock.flagMeasure,
      integral_withDensity_eq_integral_toReal_smul (hmeas i) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae; filter_upwards with U
    simp [ENNReal.toReal_ofReal (hpos i U),mul_comm]⟩

/-- 支撑在真实 λ 循环空间、总迹为一的正块给出一个共同的 shape/flag 概率。 -/
theorem cartanJointProbability {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {d : ℕ} [NeZero d] (b : ι → CartanBlock d) (K : ℕ)
    (hsupp : ∀ i j, (b i).state.col j∈flagCyclicSpace (b i).heights)
    (hnorm : ∑ i, (b i).state.trace.re=1) : IsProbabilityMeasure (cartanJointLaw b K) := by
  constructor
  rw [cartanJointLaw,Measure.finsetSum_apply]
  have he (i) : (((b i).flagMeasure K).map (Prod.mk i)) Set.univ=ENNReal.ofReal (b i).state.trace.re := by
    rw [Measure.map_apply (measurableEmbedding_prodMk_left i).measurable MeasurableSet.univ,Set.preimage_univ,
      CartanBlock.flagMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal ((cartanWeightContinuous (b i) K).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun U => cartanDensityNonneg _ _ _ (b i).positive U)]
    exact congrArg ENNReal.ofReal (cartanBlockMass _ _ _ (hsupp i))
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Complex.nonneg_iff.mp (b i).positive.trace_nonneg).1),
    hnorm,ENNReal.ofReal_one]

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace TKBounds

noncomputable local instance truncatedMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance truncatedBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩

/-- upper.tex 130–135。实际有限形状/Haar 测度的截断矩接口，原形状权重留在积分内。
    物理 Schur 分块所需的两项识别在类型中列出。 -/
theorem cartanTruncatedMoment {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {d : ℕ} [NeZero d] (b : ι → CartanBlock d) (N K r : ℕ) (hN : 0<N)
    (hsize : ∀ i, (b i).boxes=N) (hrank : ∀ i, (b i).state≠0 → (b i).rows≤r)
    (ρ A : Mat d) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (hA : star A=A) (hn : ‖A‖≤1)
    (htrace : ∀ t : ℝ, 0≤t → t≤1/2 →
      (∑ i, (b i).fullTrace A t) = (ρ*NormedSpace.exp (t • A)).trace.re^N) (x : ℝ) :
    TruncMoment (cartanJointLaw b K) {z | ((b z.1).discarded K:ℝ)≤N*x/4}
      (fun z => (b z.1).readout K A z.2/N-(ρ*A).trace.re) N x ((min K r:ℕ)*(A*A).trace.re) := by
  classical
  let μ := cartanJointLaw b K
  let mean := (ρ*A).trace.re
  let good := {z : ι × FlagUnitary d | ((b z.1).discarded K:ℝ)≤N*x/4}
  intro t ht ht1
  let Y := good.indicator (fun z => Real.exp (N*t*((b z.1).readout K A z.2/N-mean)))
  let f (i : ι) (U : FlagUnitary d) := Real.exp (t*((b i).readout K A U-N*mean))
  let ok (i : ι) := ((b i).discarded K:ℝ)≤N*x/4
  have slice (i : ι) (U : FlagUnitary d) : Y (i,U)=(if ok i then f i U else 0) := by
    by_cases hi : ok i
    · rw [ite_eq_left hi,show Y (i,U)=_ from Set.indicator_of_mem (show (i,U)∈good from hi) _]
      dsimp only [f]
      congr 1
      field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
    · exact (Set.indicator_of_notMem (show (i,U)∉good from hi) _).trans (ite_eq_right hi).symm
  have hc (i) : Continuous (fun U => Y (i,U)) := by
    simp_rw [slice]
    by_cases hi : ok i
    · simp only [ite_eq_left hi]
      exact Real.continuous_exp.comp (continuous_const.mul ((sectorReadContinuous _ A).sub continuous_const))
    · simp only [ite_eq_right hi]; exact continuous_const
  obtain ⟨hi,he⟩ := cartanJointIntegral b K Y hc
  refine ⟨hi,?_⟩
  change (∫ z, Y z ∂μ)≤_
  rw [he]
  let G := Finset.univ.filter ok
  have hs : (∑ i, ∫ U : FlagUnitary d, Y (i,U)*(b i).weight K U ∂flagHaar d)=
      ∑ i ∈ G, ∫ U : FlagUnitary d, f i U*(b i).weight K U ∂flagHaar d := by
    rw [show G=Finset.univ.filter ok from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [slice]; by_cases h : ((b i).discarded K:ℝ)≤N*x/4 <;> simp [ok,h]
  rw [hs]
  simpa only [Nat.cast_min] using cartanTruncatedBlockSum b N K r hsize hrank ρ A hρ htr hA hn t x ht ht1 (htrace t ht ht1)

end TKBounds
end
