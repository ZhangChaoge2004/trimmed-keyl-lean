import Papers.TrimmedKeyl487.Prepend
import Papers.TrimmedKeyl487.DensityLaw

open QIT QIT.TensorPower Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d n h k : ℕ}

theorem sameWeightEmbedding (a : Diagram d n) {x : Word d n → ℂ}
    (hx : Highest (rows a) x) (hne : x ≠ 0) :
    ∃ W : Matrix (Word d n) (RepIndex a) ℂ, (∀ j, W.col j ∈ orbit x) ∧ Wᴴ * W = 1 ∧
      ∀ X, tensorPowMatrix X n * W = W * repAction a X := by
  let c := magnitude (initialFlag a) / magnitude x
  have hn : c ≠ 0 := div_ne_zero (magnitudeNonzero (initialNotZero a)) (magnitudeNonzero hne)
  have hy : Highest (rows a) (c • x) := (highestSpace n (rows a)).smul_mem c hx
  have he : star (initialFlag a) ⬝ᵥ initialFlag a = star (c • x) ⬝ᵥ (c • x) := by
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← magnitudeSquare,← magnitudeSquare]
    unfold c
    rw [star_div₀]
    have hx' := magnitudeNonzero hne
    have hx'' : star (magnitude x) ≠ 0 := star_ne_zero.mpr hx'
    field_simp
  have ht := transferEmbedding (initialHighest a) hy he (modelEmbedding (heights a) (diagramOrder a))
    (repAction a) (modelColumnOrbit _ _) (modelIso _ _) (modelIntertwine _ _)
  rw [orbitScale _ _ hn] at ht
  exact ht

theorem smallerProjector {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P A : CMatrix ι) (W : Matrix ι κ ℂ) (ha : A.PosSemidef)
    (hs : Pᴴ = P) (hi : P * P = P) (hw : Wᴴ * W = 1) (hr : P * W = W) :
    (Wᴴ * A * W).trace.re ≤ (P * A).trace.re := by
  have hl := congrArg Matrix.conjTranspose hr
  rw [conjTranspose_mul,hs] at hl
  have hq := Matrix.posSemidef_conjTranspose_mul_self (P-W*Wᴴ)
  rw [conjTranspose_sub,hs,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,hi,← Matrix.mul_assoc,hr,Matrix.mul_sub,
    Matrix.mul_assoc W Wᴴ P,hl,Matrix.mul_assoc W Wᴴ,← Matrix.mul_assoc Wᴴ,hw,
    Matrix.one_mul,sub_self,sub_zero] at hq
  have hn := (Complex.nonneg_iff.mp (positivePair hq ha)).1
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at hn
  rw [trace_mul_cycle]
  exact sub_nonneg.mp hn

theorem equivTrace {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : CMatrix κ) :
    (M.submatrix e e).trace = M.trace :=
  Equiv.sum_comp e (fun i => M i i)

theorem columnTraceFormula (hd : h ≤ d) (u : Fin k → Fin (d+1))
    (e : Slots (prependColumn hd u) ≃ Fin n) (X : CMatrix (Fin d)) :
    (wordProjection hd u e * tensorPowMatrix X n).trace =
      (alternatingProj d h * tensorPowMatrixPi X h).trace * (modelAction u X).trace := by
  rw [wordProjection,prependTensor hd u e,submatrix_mul_equiv,equivTrace,columnProjection,
    ← mul_kronecker_mul,trace_kronecker,Matrix.mul_assoc,trace_mul_comm (modelBasis u),
    modelAction,Matrix.mul_assoc (modelBasis u)ᴴ]

theorem diagramColumnBound (a : Diagram d n) (hh : columnHeight (rows a) = h)
    {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    (repAction a (diagState p)).trace.re ≤
      (h.factorial : ℝ)⁻¹ * (repAction (deleteColumn a hh) (diagState p)).trace.re := by
  let b := deleteColumn a hh
  let u := heights b
  have hd : h ≤ d := hh ▸ columnDimension (rows a)
  let g := prependColumn hd u
  have hrow : rowSize g = rows a := prependShape hd a hh
  have hn : ∑ j, (g j).val = n := by rw [← boxesByRows,hrow,rowsSize]
  let e := slotOrder g hn
  have hx : Highest (rows a) (wordFlag g e 1) := by rw [← hrow];exact wordFlagHighest g e
  obtain ⟨W,hw,hi,ha⟩ := sameWeightEmbedding a hx (wordFlagNonzero g e)
  let P := wordProjection hd u e
  have hs : Pᴴ = P := by
    unfold P wordProjection
    rw [conjTranspose_submatrix,columnProjectionStar]
  have he : P * P = P := by
    unfold P wordProjection
    rw [submatrix_mul_equiv,columnProjectionIdem]
  have hr : P * W = W := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,mulVec_single_one]
    exact wordProjectionOrbit hd u e (hw j)
  have hle := smallerProjector P _ W (tensorPowMatrix_posSemidef (diagPositive hp) n) hs he hi hr
  rw [Matrix.mul_assoc,ha,← Matrix.mul_assoc,hi,Matrix.one_mul] at hle
  apply hle.trans
  unfold P
  rw [columnTraceFormula,Complex.mul_re]
  have hpos := Complex.nonneg_iff.mp (physicalPositive b (diagPositive hp)).trace_nonneg
  change (_ * (repAction b (diagState p)).trace.re -
    _ * (repAction b (diagState p)).trace.im) ≤ _
  rw [← hpos.2,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (alternatingTrace h hp ht) hpos.1

theorem stateColumnBound (a : Diagram d n) (hh : columnHeight (rows a) = h)
    {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (physicalWeight a ρ).re ≤ ((n.choose h : ℝ) / h.factorial) *
      (physicalWeight (deleteColumn a hh) ρ).re := by
  obtain ⟨p,hp',ht',he⟩ := spectralWeights hp ht
  simp only [physicalWeight,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    he]
  have hm : (multiplicity a : ℝ) ≤ (n.choose h : ℝ) * multiplicity (deleteColumn a hh) := by
    exact_mod_cast multiplicityDelete a hh
  apply (mul_le_mul hm (diagramColumnBound a hh hp' ht')
    (Complex.nonneg_iff.mp (physicalPositive a (diagPositive hp')).trace_nonneg).1
    (by positivity)).trans_eq
  ring

end
end TrimmedKeyl487
