import Papers.TrimmedKeyl487.CyclicModel

section
open Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance momentMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance momentBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance momentCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance momentProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

noncomputable def sectorRead {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d)
    (U : FlagUnitary d) : ℝ := (weightedFlagRead (donationCoefficient h) B U).re

theorem sectorReadContinuous {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) :
    Continuous (sectorRead h B) :=
  Complex.continuous_re.comp ((weightedReadSmooth _ B).continuous.comp continuous_subtype_val)

noncomputable def sectorMoment {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (g : FlagUnitary d → ℝ) : Matrix (FlagIndices h) (FlagIndices h) ℂ := fun I J =>
  (Module.finrank ℂ (flagCyclicSpace h):ℂ) *
    ∫ U : FlagUnitary d, (g U:ℂ) * normalizedFlagProjector h U I J ∂flagHaar d

noncomputable def sectorMGF {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (t : ℝ) := sectorMoment h (fun U => Real.exp (t*sectorRead h A U))

private theorem compactIntegralTime {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (f g : ℝ → G → ℂ) (t : ℝ) (hf : ∀ s, Continuous (f s))
    (hg : Continuous (fun p : ℝ × G => g p.1 p.2))
    (hd : ∀ z s, HasDerivAt (fun a => f a z) (g s z) s) :
    HasDerivAt (fun s => ∫ z, f s z ∂μ) (∫ z, g t z ∂μ) t := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (α:=ℝ) (a:=t-1) (b:=t+1)).prod
    (isCompact_univ (X:=G))).exists_bound_of_continuousOn hg.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=f) (F':=g)
    (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (.of_forall fun s => (hf s).aestronglyMeasurable)
    ((hf t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (bound:=fun _ => K) (.of_forall fun z s hs => hK (s,z) ⟨hs,Set.mem_univ z⟩)
    (integrable_const K) (.of_forall fun z s _ => hd z s)).2

/-- 对真实 Haar 旗标矩在任意实数时刻求导，保留复矩阵的每个条目。 -/
theorem sectorMGFEntryDerivative {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (t : ℝ) (I J : FlagIndices h) :
    HasDerivAt (fun s => sectorMGF h A s I J)
      (sectorMoment h (fun U => sectorRead h A U * Real.exp (t*sectorRead h A U)) I J) t := by
  let f := sectorRead h A
  let P := fun U : FlagUnitary d => normalizedFlagProjector h U I J
  have hf := sectorReadContinuous h A
  have hP := flagProjectorContinuous h I J
  have hExp : Continuous (fun p : ℝ × FlagUnitary d => Real.exp (p.1*f p.2)) :=
    Real.continuous_exp.comp (continuous_fst.mul (hf.comp continuous_snd))
  have hcast (a : ℝ → ℝ) (b : ℝ) (s : ℝ) (ha : HasDerivAt a b s) :
      HasDerivAt (fun r => (a r:ℂ)) (b:ℂ) s :=
    HasFDerivAt.comp_hasDerivAt s Complex.ofRealCLM.hasFDerivAt ha
  apply HasDerivAt.const_mul
  apply compactIntegralTime (flagHaar d)
    (fun s U => (Real.exp (s*f U):ℂ)*P U)
    (fun s U => ((f U*Real.exp (s*f U):ℝ):ℂ)*P U)
  · intro s
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hf))).mul hP
  · exact (Complex.continuous_ofReal.comp ((hf.comp continuous_snd).mul hExp)).mul (hP.comp continuous_snd)
  · intro U s
    have ht := ((hasDerivAt_id s).mul_const (f U)).exp
    have hh : HasDerivAt (fun r : ℝ => Real.exp (r*f U)) (f U*Real.exp (s*f U)) s := by
      simpa [mul_comm] using ht
    exact (hcast _ _ _ hh).mul_const _

noncomputable def sectorQuadratic {ι : Type*} [Fintype ι] (x : ι → ℂ) (K : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, star (x i)*x j*K i j).re

private theorem contractedProjector {d n : ℕ} (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (U : FlagUnitary d) :
    (∑ i, ∑ j, star (x i)*x j*normalizedFlagProjector h U i j) *
      (Module.finrank ℂ (flagCyclicSpace h):ℂ) = (cyclicFlagWeight h x U:ℂ) := by
  let v := flagAmplitude h U
  let C : ℂ := flagNormFactor h
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  let z := ∑ j, star (v j)*x j
  have he : star z = ∑ i, star (x i)*v i := by simp [z,star_sum,mul_comm]
  simp only [cyclicFlagWeight,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self]
  change (∑ i, ∑ j, star (x i)*x j*(v i*star (v j)/C))*D=D/C*(star z*z)
  rw [he]
  calc
    _ = (∑ i, (star (x i)*v i)*z)/C*D := by
      rw [Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show z = ∑ j, star (v j)*x j by rfl,Finset.mul_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- 任意测试向量的矩阵二次型等于同一 Haar 记录的 Born 加权积分。 -/
theorem sectorMomentQuadratic {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (g : FlagUnitary d → ℝ) (hg : Continuous g) :
    sectorQuadratic x (sectorMoment h g) = ∫ U : FlagUnitary d, g U * cyclicFlagWeight h x U ∂flagHaar d := by
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  let a := fun (i j : FlagIndices h) (U : FlagUnitary d) =>
    (star (x i)*x j*D)*((g U:ℂ)*normalizedFlagProjector h U i j)
  have hc (i j) : Continuous (a i j) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul (flagProjectorContinuous h i j))
  have hn : Continuous (cyclicFlagWeight h x) :=
    continuous_const.mul (Complex.continuous_normSq.comp (continuous_finsetSum _ fun i _ =>
      (((flagAmplitudeSmooth h i).continuous.comp continuous_subtype_val).star.mul_const (x i))))
  have he : (∑ i, ∑ j, star (x i)*x j*sectorMoment h g i j) =
      ∫ U : FlagUnitary d, ((g U*cyclicFlagWeight h x U:ℝ):ℂ) ∂flagHaar d := by
    calc
      _ = ∑ i, ∑ j, ∫ U, a i j U ∂flagHaar d := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp only [a,integral_const_mul,sectorMoment,D,mul_assoc]
      _ = ∫ U, ∑ i, ∑ j, a i j U ∂flagHaar d := by
        rw [integral_finsetSum Finset.univ (fun i _ => (continuous_finsetSum _ fun j _ => hc i j
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        apply Finset.sum_congr rfl; intro i _
        exact (integral_finsetSum Finset.univ (fun j _ => (hc i j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).symm
      _ = _ := by
        apply integral_congr_ae; filter_upwards with U
        rw [Complex.ofReal_mul,← contractedProjector h x U,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp [a,D]; ring
  have castIntegral := Complex.ofRealCLM.integral_comp_comm ((hg.mul hn).integrable_of_hasCompactSupport
    (μ:=flagHaar d) (HasCompactSupport.of_compactSpace _))
  exact congrArg Complex.re (he.trans castIntegral)

end TKBounds
end

section
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

private noncomputable def slotSumLinear {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) :
    (FlagIndices h → ℂ) →ₗ[ℂ] (FlagIndices h → ℂ) where
  toFun := tensorGenerator h B
  map_add' x y := by
    funext i
    simp [tensorGenerator,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [tensorGenerator,Finset.mul_sum,mul_left_comm]

noncomputable def sectorGenerator {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) :
    Matrix (FlagIndices h) (FlagIndices h) ℂ := LinearMap.toMatrix' (slotSumLinear h B)

theorem sectorGeneratorAction {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d)
    (x : FlagIndices h → ℂ) : (sectorGenerator h B).mulVec x = tensorGenerator h B x :=
  LinearMap.toMatrix'_mulVec _ _

theorem sectorGeneratorSelfAdjoint {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d)
    (hB : star B = B) : (sectorGenerator h B).conjTranspose = sectorGenerator h B := by
  classical
  ext i j
  have H : Herm B := fun i j => (congrFun (congrFun hB j) i).symm
  have hpair := tensorGeneratorHermitian h B H (Pi.single i 1) (Pi.single j 1)
  rw [← sectorGeneratorAction,← sectorGeneratorAction,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hpair
  simpa [Pi.single_apply,Matrix.col,Matrix.conjTranspose_apply] using hpair.symm

/-- 由具体逐槽生成元和迹一投影得到真正的反对易子。 -/
theorem sectorGeneratorProjector {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d)
    (hB : star B = B) (U : FlagUnitary d) (i j : FlagIndices h) :
    (sectorGenerator h B * normalizedFlagProjector h U +
      normalizedFlagProjector h U * sectorGenerator h B) i j =
      flagJordanEntry h B U i j / (flagNormFactor h:ℂ) := by
  have hrow : Matrix.vecMul (star (flagAmplitude h U)) (sectorGenerator h B) =
      star ((sectorGenerator h B).mulVec (flagAmplitude h U)) := by
    rw [Matrix.star_mulVec,sectorGeneratorSelfAdjoint h B hB]
  rw [projectorAsOuter,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    hrow,sectorGeneratorAction]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply,
    flagJordanEntry,div_eq_mul_inv]
  ring

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance sectorFlowMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance sectorFlowBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance sectorFlowCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance sectorFlowProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

noncomputable def sectorDirectional {d n : ℕ} (h : Fin n → Fin (d+1)) (A B : Mat d)
    (U : FlagUnitary d) : ℝ :=
  qrDirectional (fun i => (donationCoefficient h i).re) (flagConjugate A U) (flagConjugate B U)

theorem sectorDirectionalContinuous {d n : ℕ} (h : Fin n → Fin (d+1)) (A B : Mat d) :
    Continuous (sectorDirectional h A B) := by
  have hC (K : Mat d) : Continuous (fun U : FlagUnitary d => flagConjugate K U) :=
    (continuous_subtype_val.star.mul continuous_const).mul continuous_subtype_val
  have hT : Continuous (fun U : FlagUnitary d => qrTangent (flagConjugate B U)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    have hij : Continuous (fun U : FlagUnitary d => flagConjugate B U i j) :=
      (flagEntryCLM i j).continuous.comp (hC B)
    by_cases h1 : j < i
    · simpa [qrTangent,h1] using hij
    · by_cases h2 : i < j
      · simp only [qrTangent,h1,h2,↓reduceIte]
        exact continuous_neg.comp hij
      · simp [qrTangent,h1,h2,continuous_const]
  have hc := ((hC A).mul hT).sub (hT.mul (hC A))
  unfold sectorDirectional qrDirectional
  apply continuous_finsetSum; intro i _
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  exact (flagEntryCLM i i).continuous.comp hc

private theorem readCast {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) (U : FlagUnitary d) :
    (sectorRead h B U:ℂ) = weightedFlagRead (donationCoefficient h) B U := by
  have hc (i : Fin d) : ((donationCoefficient h i).re:ℂ) = donationCoefficient h i := by
    rw [donationEndpoints]; simp
  simp [sectorRead,weightedFlagRead,Complex.mul_re,Complex.ofReal_sum,hc]

/-- 把真实 Haar 分部积分写成有限矩阵等式。两侧使用同一迹一投影与同一维数因子。 -/
theorem sectorMomentJordan {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A B : Mat d) (hB : star B=B) (t : ℝ) :
    sectorGenerator h B * sectorMGF h A t + sectorMGF h A t * sectorGenerator h B =
      sectorMoment h (fun U => (2*sectorRead h B U - t*sectorDirectional h A B U)*
        Real.exp (t*sectorRead h A U)) := by
  let T := sectorGenerator h B
  let P := normalizedFlagProjector h
  let w := keylExponentialWeight h A t
  let μ := flagHaar d
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  have hw : Continuous (fun U : FlagUnitary d => w U) :=
    (keylWeightRegular h A t).1.continuous.comp continuous_subtype_val
  have hi (i j) : Integrable (fun U : FlagUnitary d => w U * P U i j) μ :=
    (hw.mul (flagProjectorContinuous h i j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (i j) : sectorMGF h A t i j = D * ∫ U : FlagUnitary d, w U * P U i j ∂μ := rfl
  ext i j
  have hleft : (T*sectorMGF h A t) i j =
      D*(∫ U : FlagUnitary d, w U*(T*P U) i j ∂μ) := by
    simp only [Matrix.mul_apply,hm,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun k _ =>
      ((hi k j).const_mul (T i k)).congr (.of_forall fun z => by ring))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [show (fun U : FlagUnitary d => w U*(T i k*P U k j)) = fun U : FlagUnitary d => T i k*(w U*P U k j)
      by funext U; ring,integral_const_mul]; ring
  have hright : (sectorMGF h A t*T) i j =
      D*(∫ U : FlagUnitary d, w U*(P U*T) i j ∂μ) := by
    simp only [Matrix.mul_apply,hm,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun k _ =>
      ((hi i k).mul_const (T k j)).congr (.of_forall fun z => by ring))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [← mul_assoc,integral_mul_const]
  have hc1 : Continuous (fun U : FlagUnitary d => w U*(T*P U) i j) := hw.mul
    (continuous_finsetSum _ fun k _ => continuous_const.mul (flagProjectorContinuous h k j))
  have hc2 : Continuous (fun U : FlagUnitary d => w U*(P U*T) i j) := hw.mul
    (continuous_finsetSum _ fun k _ => (flagProjectorContinuous h i k).mul continuous_const)
  change (T*sectorMGF h A t) i j + (sectorMGF h A t*T) i j = _
  rw [hleft,hright,← mul_add,← integral_add
    (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply congrArg (D*·)
  calc
    _ = ∫ U : FlagUnitary d, (w U*flagJordanEntry h B U i j)/(flagNormFactor h:ℂ) ∂μ := by
      apply integral_congr_ae; filter_upwards with U
      rw [← mul_add,← Matrix.add_apply,sectorGeneratorProjector h B hB]; ring
    _ = _ := by
      rw [normalizedExponentialFlow h A B hB]
      apply integral_congr_ae; filter_upwards with U
      simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,readCast]
      rfl

private theorem sectorReadSum {d n : ℕ} (h : Fin n → Fin (d+1)) (B : Mat d) (U : FlagUnitary d) :
    sectorRead h B U = ∑ i, (donationCoefficient h i).re * (flagConjugate B U i i).re := by
  simp [sectorRead,weightedFlagRead,Complex.mul_re]

/-- 论文第 83–87 行。把真实 QR 方向的控制量写成实际读数与不随记录变化的迹。 -/
theorem sectorDirectionalBounds {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (hA : star A=A) (hbound : ‖A‖ ≤ 1) (U : FlagUnitary d) :
    let G := sectorRead h (A*A) U +
      ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re
    0 ≤ sectorDirectional h A A U ∧ sectorDirectional h A A U ≤ 2*G ∧
      |sectorDirectional h A (A*A) U| ≤ 2*G := by
  let H := flagConjugate A U
  have hs : star (A*A)=A*A := by simp [star_mul,hA]
  have hu := (Unitary.mem_iff.mp U.property).2
  have hsq : H*H=flagConjugate (A*A) U := by
    calc
      _ = star U.val*(A*((U.val*star U.val)*(A*U.val))) := by simp only [H,flagConjugate,mul_assoc]
      _ = _ := by rw [hu,one_mul]; simp [flagConjugate,mul_assoc]
  have htr : (∑ i, (flagConjugate (A*A) U i i).re) = (Matrix.trace (A*A)).re := by
    rw [← Complex.re_sum]
    change (Matrix.trace (star U.val*(A*A)*U.val)).re=_
    rw [Matrix.trace_mul_cycle,hu,one_mul]
  have he := physicalReadBounds h A hA hbound U
  dsimp only at he ⊢
  rw [donatedReadDerivative h A A hA U,donatedReadDerivative h A (A*A) hs U] at he
  simp only [Complex.ofReal_re] at he
  change 0 ≤ sectorDirectional h A A U ∧ sectorDirectional h A A U ≤
    2*(∑ i, ((donationCoefficient h i).re+((positiveRows (rowsOfColumns h)).card:ℝ))*((H*H) i i).re) ∧
    |sectorDirectional h A (A*A) U| ≤ 2*(∑ i, ((donationCoefficient h i).re+
      ((positiveRows (rowsOfColumns h)).card:ℝ))*((H*H) i i).re) at he
  simpa only [hsq,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,htr,← sectorReadSum] using he

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance comparisonMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance comparisonBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance comparisonCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance comparisonProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

private theorem bornWeightCont {d n : ℕ} (h : Fin n → Fin (d+1)) (x : FlagIndices h → ℂ) :
    Continuous (cyclicFlagWeight h x) :=
  continuous_const.mul (Complex.continuous_normSq.comp (continuous_finsetSum _ fun i _ =>
    ((flagAmplitudeSmooth h i).continuous.comp continuous_subtype_val).star.mul_const (x i)))

private noncomputable def bornExpectation {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) : C(FlagUnitary d,ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∫ U : FlagUnitary d, g U * cyclicFlagWeight h x U ∂flagHaar d
  map_add' f g := by
    simp only [ContinuousMap.add_apply,add_mul]
    exact integral_add ((f.continuous.mul (bornWeightCont h x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((g.continuous.mul (bornWeightCont h x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' a f := by simp [ContinuousMap.smul_apply,mul_assoc,integral_const_mul]

private theorem bornExpectationMono {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (x : FlagIndices h → ℂ) (f g : C(FlagUnitary d,ℝ)) (hle : ∀ U, f U ≤ g U) :
    bornExpectation h x f ≤ bornExpectation h x g := by
  apply integral_mono
    ((f.continuous.mul (bornWeightCont h x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((g.continuous.mul (bornWeightCont h x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro U
  apply mul_le_mul_of_nonneg_right (hle U)
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)

noncomputable def sectorMGFDerivative {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (t : ℝ) :=
  sectorMoment h (fun U => sectorRead h A U * Real.exp (t*sectorRead h A U))

noncomputable def sectorAuxMoment {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (t : ℝ) :=
  sectorMoment h (fun U => (sectorRead h (A*A) U +
    ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re) * Real.exp (t*sectorRead h A U))

private theorem twoFlowScalar (l a b h j s u v k t : ℝ) (ht : 0 ≤ t)
    (ha : u ≤ 2*h) (hb : v ≤ 2*h) (eqh : h=b+k*l)
    (eqj : j=2*a-t*u) (eqs : s=2*b-t*v) :
    a ≤ j/2+t*h ∧ 2*(1-t)*h ≤ s+2*k*l := by
  constructor
  · linarith only [eqj,mul_le_mul_of_nonneg_left ha ht]
  · linarith only [eqh,eqs,mul_le_mul_of_nonneg_left hb ht]

set_option maxHeartbeats 700000 in
/-- 两条不等式都在同一个真实 Haar 测量和任意张量测试向量上成立。 -/
theorem sectorMGFTwoFlows {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1)) (A : Mat d)
    (hA : star A=A) (hbound : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : FlagIndices h → ℂ) :
    let L := sectorMGF h A t
    let q := sectorQuadratic x
    let H := q (sectorAuxMoment h A t)
    let J := fun B : Mat d => q (sectorGenerator h B*L+L*sectorGenerator h B)
    q (sectorMGFDerivative h A t) ≤ J A/2+t*H ∧
      2*(1-t)*H ≤ J (A*A)+2*((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re*q L := by
  let B := A*A
  let K := ((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace B).re
  let f (D : Mat d) : C(FlagUnitary d,ℝ) := ⟨_,sectorReadContinuous h D⟩
  let X (D : Mat d) : C(FlagUnitary d,ℝ) := ⟨_,sectorDirectionalContinuous h A D⟩
  let w : C(FlagUnitary d,ℝ) := ⟨fun U => Real.exp (t*f A U),
    Real.continuous_exp.comp (continuous_const.mul (f A).continuous)⟩
  let G := f B + K • (1 : C(FlagUnitary d,ℝ))
  let E := bornExpectation h x
  let L := sectorMGF h A t
  have hq (g : C(FlagUnitary d,ℝ)) : sectorQuadratic x (sectorMoment h g)=E g :=
    sectorMomentQuadratic h x g g.continuous
  have hJ (D : Mat d) (hD : star D=D) :
      sectorQuadratic x (sectorGenerator h D*L+L*sectorGenerator h D) =
        2*E (f D*w)-t*E (X D*w) := by
    rw [show L = sectorMGF h A t by rfl,sectorMomentJordan h A D hD t]
    apply (hq (((2:ℝ) • f D - t • X D)*w)).trans
    have he : ((2:ℝ) • f D - t • X D)*w=(2:ℝ) • (f D*w) - t • (X D*w) := by
      ext U; change (2 * f D U - t * X D U) * w U = _; simp [sub_mul,mul_assoc]
    rw [he,map_sub,map_smul,map_smul]; rfl
  have hG : E (G*w)=E (f B*w)+K*E w := by
    have he : G*w=f B*w+K • w := by ext U; change (f B U+K*1)*w U=_; simp [add_mul]
    rw [he,map_add,map_smul]; rfl
  have hup (D : Mat d) (hd : ∀ U, X D U ≤ 2*G U) : E (X D*w) ≤ 2*E (G*w) := by
    have m := bornExpectationMono h x (X D*w) ((2:ℝ) • (G*w)) (fun U => by
      change X D U*w U ≤ 2*(G U*w U)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd U) (Real.exp_pos _).le)
    change E (X D*w) ≤ E ((2:ℝ) • (G*w)) at m
    simpa only [map_smul,smul_eq_mul] using m
  have hdA := hup A fun U => by
    simpa [G,K,B,f,X] using (sectorDirectionalBounds h A hA hbound U).2.1
  have hdB := hup B fun U => by
    simpa [G,K,B,f,X] using (le_abs_self _).trans (sectorDirectionalBounds h A hA hbound U).2.2
  have hB : star B=B := by simp [B,star_mul,hA]
  have heH : sectorQuadratic x (sectorAuxMoment h A t) = E (G*w) := by
    have hh := hq (G*w)
    convert hh using 1
    unfold sectorAuxMoment
    congr 2
    funext U
    simp [G,B,f,K,w]
  have heD : sectorQuadratic x (sectorMGFDerivative h A t) = E (f A*w) := hq (f A*w)
  have heL : sectorQuadratic x L=E w := hq w
  dsimp only
  let j (D : Mat d) := sectorQuadratic x (sectorGenerator h D*L+L*sectorGenerator h D)
  have hr := twoFlowScalar (E w) (E (f A*w)) (E (f B*w)) (E (G*w)) (j A) (j B)
    (E (X A*w)) (E (X B*w)) K t ht hdA hdB hG (hJ A hA) (hJ B hB)
  constructor
  · exact heD.le.trans (hr.1.trans_eq (congrArg (fun z => j A/2+t*z) heH.symm))
  · calc
      _ = 2*(1-t)*E (G*w) := congrArg (2*(1-t)*·) heH
      _ ≤ j B+2*K*E w := hr.2
      _ = j B+2*K*sectorQuadratic x L := congrArg (fun z => j B+2*K*z) heL.symm
      _ = _ := by dsimp only [K]; rw [← mul_assoc (2:ℝ)]

/-- 消去同一辅助矩 H，保留 t/(1−t) 和实际二次型。 -/
theorem sectorMGFDifferentialBound {d n : ℕ} [NeZero d] (h : Fin n → Fin (d+1))
    (A : Mat d) (hA : star A=A) (hbound : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t<1)
    (x : FlagIndices h → ℂ) :
    let L := sectorMGF h A t
    let q := sectorQuadratic x
    let J := fun B : Mat d => q (sectorGenerator h B*L+L*sectorGenerator h B)
    q (sectorMGFDerivative h A t) ≤ J A/2 +
      t/(2*(1-t))*(J (A*A)+2*((positiveRows (rowsOfColumns h)).card:ℝ)*(Matrix.trace (A*A)).re*q L) := by
  dsimp only
  obtain ⟨ha,hb⟩ := sectorMGFTwoFlows h A hA hbound ht x
  have hden : 0 < 2*(1-t) := by linarith
  have hle := (le_div_iff₀ hden).mpr (by simpa only [mul_comm (2*(1-t))] using hb)
  calc
    _ ≤ _ := ha
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hle ht)
    _ = _ := by ring

end TKBounds
end

section
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

private theorem tensorEntryChangeSlot {d n : ℕ} (h : Fin n → Fin (d+1)) (M : Mat d)
    (I J : FlagIndices h) (b : Fin n) (j : Fin (h b).val) (k : Fin d) :
    flagTensorAction h M (Function.update I b (Function.update (I b) j k)) J =
      (M k (J b j)*(∏ q ∈ Finset.univ.erase j, M (I b q) (J b q)))*
        ∏ c ∈ Finset.univ.erase b, ∏ q, M (I c q) (J c q) := by
  classical
  unfold flagTensorAction
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),Function.update_self]
  congr 1
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
  · exact Finset.prod_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]

/-- 单体曲线在给定时刻满足 M'=BM 时，完整张量作用的每个条目有左导数 T_B R(M)。 -/
theorem sectorTensorActionDerivative {d n : ℕ} (h : Fin n → Fin (d+1)) (M : ℝ → Mat d)
    (B : Mat d) (t : ℝ) (hM : ∀ i j, HasDerivAt (fun s => M s i j) ((B*M t) i j) t)
    (I J : FlagIndices h) :
    HasDerivAt (fun s => flagTensorAction h (M s) I J)
      ((sectorGenerator h B*flagTensorAction h (M t)) I J) t := by
  classical
  have hd := HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun (b : Fin n) _ =>
    HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun (j : Fin (h b).val) _ => hM (I b j) (J b j)))
  have he := congrFun (sectorGeneratorAction h B (fun K => flagTensorAction h (M t) K J)) I
  change (sectorGenerator h B*flagTensorAction h (M t)) I J = _ at he
  rw [he]
  convert hd using 1
  · rfl
  unfold tensorGenerator
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.mul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [tensorEntryChangeSlot]; ring

theorem sectorCommutesAtDerivative {ι : Type*} [Fintype ι] (p : ℝ → Matrix ι ι ℂ)
    (V K : Matrix ι ι ℂ) (hd : ∀ i j, HasDerivAt (fun s => p s i j) (V i j) 0)
    (hc : ∀ s, Commute (p s) K) : Commute V K := by
  ext i j
  have hl := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hd i k).mul_const (K k j))
  have hr := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hd k j).const_mul (K i k))
  change HasDerivAt (fun s => (p s*K) i j) ((V*K) i j) 0 at hl
  change HasDerivAt (fun s => (K*p s) i j) ((K*V) i j) 0 at hr
  have he : (fun s => (p s*K) i j) = fun s => (K*p s) i j := by funext s; rw [(hc s).eq]
  rw [he] at hl
  exact hl.unique hr

/-- 从完整张量作用的乘法性和两次真实求导推出对易，特别适用于 A 和 A²。 -/
theorem sectorGeneratorsCommute {d n : ℕ} (h : Fin n → Fin (d+1)) (A B : Mat d)
    (hab : Commute A B) : Commute (sectorGenerator h A) (sectorGenerator h B) := by
  let p (K : Mat d) (s : ℝ) := 1+s • K
  have hp (K : Mat d) (i j : Fin d) :
      HasDerivAt (fun s => p K s i j) ((K*p K 0) i j) 0 := by
    simp only [p,zero_smul,add_zero,mul_one,Matrix.add_apply,Matrix.smul_apply]
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (K i j)).const_add ((1:Mat d) i j))
  have hD (K : Mat d) (i j : FlagIndices h) : HasDerivAt (fun s => flagTensorAction h (p K s) i j)
      (sectorGenerator h K i j) 0 := by
    simpa only [p,zero_smul,add_zero,flagTensorActionOne,mul_one] using
      sectorTensorActionDerivative h (p K) K 0 (hp K) i j
  apply sectorCommutesAtDerivative _ _ _ (hD A)
  intro s
  apply Commute.symm
  apply sectorCommutesAtDerivative _ _ _ (hD B)
  intro t
  have hc : Commute (p B t) (p A s) := by
    apply Commute.add_left (Commute.one_left _)
    exact (Commute.one_right _).add_right ((hab.symm.smul_left t).smul_right s)
  change flagTensorAction h (p B t)*flagTensorAction h (p A s) =
    flagTensorAction h (p A s)*flagTensorAction h (p B t)
  rw [← flagTensorActionMul,← flagTensorActionMul,hc.eq]

end TKBounds
end
