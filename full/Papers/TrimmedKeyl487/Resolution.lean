import Papers.TrimmedKeyl487.Seeds
import Papers.TrimmedKeyl487.Projections
import Papers.TrimmedKeyl487.Compression

open QIT QIT.TensorPower Matrix NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

theorem seedImage (a : Diagram d n) (j : Fin (multiplicity a)) :
    LinearMap.range (seedEmbedding a j).mulVecLin = orbit (seed a j) := by
  let W := seedEmbedding a j
  apply orbitIrreducible (seedHighest a j)
  · apply unitaryInvariantIff.mpr
    intro X x hx
    obtain ⟨v,rfl⟩ := hx
    refine ⟨repAction a X *ᵥ v,?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, seedEmbeddingAction]
  · intro x hx
    obtain ⟨v,rfl⟩ := hx
    have he : W *ᵥ v = ∑ i, v i • W.col i := by
      funext p
      rw [Finset.sum_apply]
      change ∑ i, W p i * v i = _
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    change W *ᵥ v ∈ orbit (seed a j)
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (seedEmbeddingCol a j i))
  · let i : RepIndex a := ⟨0,modelDimPos (heights a)⟩
    let v : RepIndex a → ℂ := Pi.single i 1
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨W *ᵥ v,⟨v,rfl⟩,?_⟩
    intro hz
    have ht := congrArg (fun u => Wᴴ *ᵥ u) hz
    change Wᴴ *ᵥ W *ᵥ v = Wᴴ *ᵥ 0 at ht
    rw [mulVec_mulVec, show Wᴴ * W = 1 from seedEmbeddingIso a j, one_mulVec,mulVec_zero] at ht
    have hi := congrFun ht i
    simp [v] at hi

abbrev CopiesIndex (d n : ℕ) := Σ a : Diagram d n, Fin (multiplicity a)

def resolution (d n : ℕ) : CMatrix (Word d n) :=
  ∑ s : CopiesIndex d n, seedEmbedding s.1 s.2 * (seedEmbedding s.1 s.2)ᴴ

theorem resolutionEmbedding (a : Diagram d n) (j : Fin (multiplicity a)) :
    resolution d n * seedEmbedding a j = seedEmbedding a j := by
  unfold resolution
  rw [Matrix.sum_mul, Finset.sum_eq_single (⟨a,j⟩ : CopiesIndex d n)]
  · dsimp only
    rw [Matrix.mul_assoc,seedEmbeddingIso,Matrix.mul_one]
  · rintro ⟨b,l⟩ _ hne
    dsimp only
    rw [Matrix.mul_assoc,seedEmbeddingOrthogonal hne,Matrix.mul_zero]
  · simp

theorem resolutionSeed (a : Diagram d n) (j : Fin (multiplicity a)) :
    resolution d n *ᵥ seed a j = seed a j := by
  have h := orbitSelf (seed a j)
  rw [← seedImage a j] at h
  obtain ⟨u,hu⟩ := h
  rw [mulVecLin_apply] at hu
  exact (congrArg (resolution d n *ᵥ ·) hu).symm.trans (by
    rw [mulVec_mulVec,resolutionEmbedding,hu])

theorem resolutionHighest (a : Diagram d n) (x : Word d n → ℂ) (hx : Highest (rows a) x) :
    resolution d n *ᵥ x = x := by
  let L := highestSpace n (rows a)
  have hm : resolution d n * basisMatrix L = basisMatrix L := by
    ext i j
    exact congrFun (resolutionSeed a j) i
  have he := basisResolves L (show x ∈ L from hx)
  rw [← mulVec_mulVec] at he
  exact (congrArg (resolution d n *ᵥ ·) he).symm.trans (by
    rw [mulVec_mulVec _ (resolution d n),hm,he])

theorem seedAdjointAction (a : Diagram d n) (j : Fin (multiplicity a)) (X : CMatrix (Fin d)) :
    (seedEmbedding a j)ᴴ * tensorPowMatrix X n = repAction a X * (seedEmbedding a j)ᴴ := by
  have h := congrArg Matrix.conjTranspose (seedEmbeddingAction a j Xᴴ)
  unfold repAction at *
  rw [conjTranspose_mul, copiesStar, conjTranspose_conjTranspose, conjTranspose_mul, modelStar,
    conjTranspose_conjTranspose] at h
  exact h

theorem resolutionCommutes (X : CMatrix (Fin d)) :
    resolution d n * tensorPowMatrix X n = tensorPowMatrix X n * resolution d n := by
  unfold resolution
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,j⟩ _
  dsimp only
  rw [Matrix.mul_assoc, seedAdjointAction, ← Matrix.mul_assoc (tensorPowMatrix X n),
    seedEmbeddingAction,Matrix.mul_assoc]

theorem resolutionOne (d n : ℕ) : resolution d n = 1 := by
  let L := LinearMap.ker ((resolution d n - 1).mulVecLin)
  have hmem (x : Word d n → ℂ) : x ∈ L ↔ resolution d n *ᵥ x = x := by
    unfold L
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero]
  have ht : TensorInvariant L := by
    intro X x hx
    rw [hmem,mulVec_mulVec,resolutionCommutes,← mulVec_mulVec,(hmem x).mp hx]
  have he : L = ⊤ := fullOfHighest ht (fun lam hl hs x hx =>
    (hmem x).mpr (resolutionHighest (⟨lam,hl,hs⟩ : Diagram d n) x hx))
  apply Matrix.mulVec_injective
  funext x
  rw [one_mulVec]
  exact (hmem x).mp (by rw [he];exact Submodule.mem_top)

/-- 真实张量输入上与单体矩阵无关的分块。重数按最高权空间的维数定义。 -/
def physicalBlocks (d n : ℕ) :
    CopyBlocks (Fin d) (Diagram d n) RepIndex multiplicity n where
  W := seedEmbedding
  act := repAction
  iso := seedEmbeddingIso
  complete := by
    have h := resolutionOne d n
    unfold resolution at h
    rw [Fintype.sum_sigma] at h
    exact h
  intertwine X a j := seedEmbeddingAction a j X

def physicalWeight (a : Diagram d n) (ρ : CMatrix (Fin d)) :=
  (multiplicity a : ℂ) * (repAction a ρ).trace

theorem physicalState (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    blockState (physicalBlocks d n) a ρ = multiplicity a • repAction a ρ :=
  blockMultiplicity (physicalBlocks d n) ρ a

theorem physicalMass (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    (blockState (physicalBlocks d n) a ρ).trace = physicalWeight a ρ := by
  rw [physicalState, trace_smul, nsmul_eq_mul]
  rfl

theorem physicalNormalization (n : ℕ) {ρ : CMatrix (Fin d)} (ht : ρ.trace = 1) :
    ∑ a : Diagram d n, physicalWeight a ρ = 1 :=
  blockTraceNormalization (physicalBlocks d n) ht

theorem physicalPositive (a : Diagram d n) {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    (repAction a ρ).PosSemidef := by
  let W := seedEmbedding a ⟨0,multiplicityPos a⟩
  have he : Wᴴ * tensorPowMatrix ρ n * W = repAction a ρ :=
    blockCompression (physicalBlocks d n) ρ a ⟨0,multiplicityPos a⟩
  rw [← he]
  exact (tensorPowMatrix_posSemidef hp n).conjTranspose_mul_mul_same W

theorem physicalWeightNonneg (a : Diagram d n) {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    0 ≤ physicalWeight a ρ := by
  rw [← physicalMass]
  exact (blockStatePSD (physicalBlocks d n) a hp).trace_nonneg

theorem physicalWeightZero (a : Diagram d n) {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    physicalWeight a ρ = 0 ↔ repAction a ρ = 0 := by
  unfold physicalWeight
  rw [mul_eq_zero, (physicalPositive a hp).trace_eq_zero_iff]
  simp [(multiplicityPos a).ne']

theorem physicalShapeBound (a : Diagram d n) (ρ : CMatrix (Fin d)) {r : ℕ}
    (hr : ρ.rank ≤ r) (hp : physicalWeight a ρ ≠ 0) :
    rowCount (heights a) ≤ r ∧
      rowCount (shortCols (heights a) (cutoff d n)) ≤ min (cutoff d n) r :=
  ⟨modelRankRows _ ρ hr (multiplicity a) hp,
    modelShortRows _ (heightsSorted a) ρ hr (multiplicity a) hp _⟩

theorem physicalEvent (a : Diagram d n) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian)
    (E : CMatrix (Word d n)) :
    (labelProjection (physicalBlocks d n) a * E * labelProjection (physicalBlocks d n) a *
      tensorPowMatrix ρ n).trace = (blockEffect (physicalBlocks d n) a E * repAction a ρ).trace :=
  labelEvent (physicalBlocks d n) hh a E

theorem physicalMarginal (n : ℕ) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian)
    (E : CMatrix (Word d n)) :
    (∑ a : Diagram d n, (labelProjection (physicalBlocks d n) a * E *
      labelProjection (physicalBlocks d n) a * tensorPowMatrix ρ n).trace) =
        (E * tensorPowMatrix ρ n).trace := labelMarginal (physicalBlocks d n) hh E

theorem physicalLabelMass (a : Diagram d n) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian) :
    (labelProjection (physicalBlocks d n) a * tensorPowMatrix ρ n).trace = physicalWeight a ρ := by
  have h := physicalEvent a hh 1
  rw [Matrix.mul_one,labelIdem] at h
  rw [h,← physicalMass]
  unfold blockState blockEffect
  rw [Matrix.sum_mul,trace_sum,trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [blockCompression, Matrix.mul_one, (physicalBlocks d n).iso, Matrix.one_mul]
  rfl

theorem physicalTraceExp (n : ℕ) {ρ A : CMatrix (Fin d)} (hp : ρ.IsHermitian)
    (ha : A.IsHermitian) (t : ℝ) :
    (∑ a : Diagram d n, (multiplicity a : ℝ) *
      (exp (t • blockGenerator (physicalBlocks d n) A a) * repAction a ρ).trace.re) =
      (ρ * exp (t • A)).trace.re ^ n := by
  refine Eq.trans ?_ (blockGeneratorTrace (physicalBlocks d n) hp ha t)
  apply Finset.sum_congr rfl
  intro a _
  rw [physicalState,Matrix.smul_mul,trace_smul,nsmul_eq_mul,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,trace_mul_comm]

end
end TrimmedKeyl487
