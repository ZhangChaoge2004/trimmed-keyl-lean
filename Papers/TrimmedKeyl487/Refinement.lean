import Papers.TrimmedKeyl487.TraceDensity

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {Y ι : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι] {d n : ℕ}

instance : MeasurableSpace (Diagram d n) := ⊤

instance : MeasurableSingletonClass (Diagram d n) := ⟨fun _ => trivial⟩

def compressLinear (P : CMatrix ι) : CMatrix ι →ₗ[ℂ] CMatrix ι where
  toFun X := P * X * P
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

abbrev Record (d n : ℕ) (Y : Type) := Diagram d n × Y

abbrev schurProjector (a : Diagram d n) := labelProjection (jointBlocks d n) a

def labelSlice (a : Diagram d n) (S : Set (Record d n Y)) : Set Y :=
  (fun y => (a,y)) ⁻¹' S

theorem sliceMeasurable (a : Diagram d n) {S : Set (Record d n Y)} (h : MeasurableSet S) :
    MeasurableSet (labelSlice a S) :=
  (measurable_const.prodMk measurable_id) h

def refinedVector (M : GeneralPOVM Y (Word d n)) :
    VectorMeasure (Record d n Y) (CMatrix (Word d n)) :=
  ∑ a : Diagram d n, (M.effect.map (fun y => (a,y))).mapRange
    (compressLinear (schurProjector a)).toAddMonoidHom
      (compressLinear (schurProjector a)).continuous_of_finiteDimensional

theorem refinedEntry (M : GeneralPOVM Y (Word d n)) {S : Set (Record d n Y)}
    (hs : MeasurableSet S) :
    refinedVector M S = ∑ a : Diagram d n,
      schurProjector a * M.effect (labelSlice a S) * schurProjector a := by
  let L : VectorMeasure (Record d n Y) (CMatrix (Word d n)) →+ CMatrix (Word d n) :=
    { toFun := fun v => v S
      map_zero' := rfl
      map_add' := by intros; rfl }
  change L (refinedVector M) = _
  rw [refinedVector,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hm : Measurable (fun y : Y => (a,y)) := measurable_const.prodMk measurable_id
  have he := VectorMeasure.map_apply M.effect hm hs
  exact congrArg (compressLinear (schurProjector a)) he

def schurRefinement (M : GeneralPOVM Y (Word d n)) : GeneralPOVM (Record d n Y) (Word d n) where
  effect := refinedVector M
  positive S hs := by
    rw [refinedEntry M hs]
    exact Matrix.posSemidef_sum _ (fun a _ =>
      compressedEffect (M.positive _ (sliceMeasurable a hs)) (labelHermitian (jointBlocks d n) a))
  total := by
    rw [refinedEntry M MeasurableSet.univ,← labelsComplete (jointBlocks d n)]
    apply Finset.sum_congr rfl
    intro a _
    rw [show labelSlice a (Set.univ : Set (Record d n Y)) = Set.univ from rfl,
      M.total,Matrix.mul_one]
    exact labelIdem _ _

theorem refinedMarginal (M : GeneralPOVM Y (Word d n)) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian)
    {B : Set Y} (hb : MeasurableSet B) :
    ((schurRefinement M).effect (Prod.snd ⁻¹' B) * tensorPowMatrix ρ n).trace =
      (M.effect B * tensorPowMatrix ρ n).trace := by
  change (refinedVector M _ * _).trace = _
  rw [refinedEntry M (measurable_snd hb),Matrix.sum_mul,trace_sum]
  exact labelMarginal (jointBlocks d n) hh (M.effect B)

theorem refinedEvent (M : GeneralPOVM Y (Word d n)) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian)
    {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    ((schurRefinement M).effect S * tensorPowMatrix ρ n).trace =
      ∑ a : Diagram d n, (blockEffect (jointBlocks d n) a (M.effect (labelSlice a S)) *
        repAction a ρ).trace := by
  change (refinedVector M _ * _).trace = _
  rw [refinedEntry M hs,Matrix.sum_mul,trace_sum]
  exact Finset.sum_congr rfl fun a _ => labelEvent (jointBlocks d n) hh a _

theorem labelOnCopy (a : Diagram d n) (j : Fin (multiplicity a)) :
    schurProjector a * jointEmbedding a j = jointEmbedding a j := by
  change (∑ k, jointEmbedding a k * (jointEmbedding a k)ᴴ) * jointEmbedding a j = _
  rw [Matrix.sum_mul,Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc,jointIso,Matrix.mul_one]
  · intro k _ h
    have he : (⟨a,k⟩ : CopiesIndex d n) ≠ ⟨a,j⟩ :=
      fun eq => h (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
    rw [Matrix.mul_assoc,jointOffDiagonal he,Matrix.mul_zero]
  · simp

theorem refinedPartialTrace (a : Diagram d n) (D : CMatrix (Word d n)) :
    blockEffect (jointBlocks d n) a (schurProjector a * D * schurProjector a) =
    blockEffect (jointBlocks d n) a D := by
  apply Finset.sum_congr rfl
  intro j _
  let W := jointEmbedding a j
  have hl : Wᴴ * schurProjector a = Wᴴ := by
    have h := congrArg Matrix.conjTranspose (labelOnCopy a j)
    rw [conjTranspose_mul,(show (schurProjector a)ᴴ = _ from (labelHermitian _ a).eq)] at h
    exact h
  change Wᴴ * (schurProjector a * D * schurProjector a) * W = Wᴴ * D * W
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc _ (schurProjector a),
    show schurProjector a * W = W from labelOnCopy a j]

end
end TrimmedKeyl487
