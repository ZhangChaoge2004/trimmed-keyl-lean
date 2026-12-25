import Papers.TrimmedKeyl487.Alphabet
import Papers.TrimmedKeyl487.Frame

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ}

theorem projectedGrid (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) :
    shapeGrid (projectedShape a hb) = shapeGrid a := by
  unfold shapeGrid
  rw [projectedHeight]

theorem gridInjective : Function.Injective (shapeGrid (d := d) (n := n)) := by
  intro a u h
  have he : heights a = heights u := funext fun p => Fin.ext (congrFun h p)
  apply rowsInjective
  rw [← heightsRows a,← heightsRows u,he]

def embeddedShape (h : b ≤ d) (a : Diagram b n) : Diagram d n :=
  projectedShape a (fun p => (gridFits a p).trans h)

theorem embeddedGrid (h : b ≤ d) (a : Diagram b n) : shapeGrid (embeddedShape h a) = shapeGrid a :=
  projectedGrid a _

theorem embeddedFits (h : b ≤ d) (a : Diagram b n) : ∀ p, shapeGrid (embeddedShape h a) p ≤ b := by
  rw [embeddedGrid]
  exact gridFits a

theorem embeddedInverse (h : b ≤ d) (a : Diagram b n) :
    projectedShape (embeddedShape h a) (embeddedFits h a) = a := by
  apply gridInjective
  rw [projectedGrid,embeddedGrid]

theorem projectedInverse (h : b ≤ d) (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) :
    embeddedShape h (projectedShape a hb) = a := by
  apply gridInjective
  rw [embeddedGrid,projectedGrid]

theorem embeddedInjective (h : b ≤ d) : Function.Injective (embeddedShape (n := n) h) := by
  intro a u he
  apply gridInjective
  rw [← embeddedGrid h a,he,embeddedGrid]

theorem embeddedLabels (h : b ≤ d) (a : Diagram d n) :
    a ∈ Set.range (embeddedShape (n := n) h) ↔ rowCount (heights a) ≤ b := by
  rw [← gridFitsIff]
  constructor
  · rintro ⟨u,rfl⟩
    exact embeddedFits h u
  · intro hb
    exact ⟨_,projectedInverse h a hb⟩

theorem embeddedWeight (h : b ≤ d) (a : Diagram b n)
    {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    physicalWeight (embeddedShape h a) (planeState J) =
      physicalWeight a ((b : ℝ)⁻¹ • (1 : CMatrix (Fin b))) := by
  have hi : (1 : CMatrix (Fin b))ᴴ * 1 = 1 := by simp
  have ht := planeWeight a hi
  simp only [planeState,conjTranspose_one,Matrix.one_mul] at ht
  rw [planeWeight _ hj,ht,← projectedMultiplicity _ h (embeddedFits h a),
    projectedDim _ (embeddedFits h a),embeddedInverse,sectorDimFull]

theorem labelDistribution {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (hb : 0 < b)
    {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) (a : Diagram d n) :
    ((schurRefinement M).effect (Prod.fst ⁻¹' {a}) * tensorPowMatrix (planeState J) n).trace =
      ∑ u : Diagram b n, if embeddedShape h u = a then
        physicalWeight u ((b : ℝ)⁻¹ • (1 : CMatrix (Fin b))) else 0 := by
  rw [refinedLabel,schurProjector,jointLabel,physicalLabelMass a (planePositive _).isHermitian]
  by_cases he : a ∈ Set.range (embeddedShape (n := n) h)
  · obtain ⟨u,rfl⟩ := he
    simp only [(embeddedInjective h).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact embeddedWeight h u hj
  · have hz := not_iff_not.mpr (embeddedLabels h a) |>.mp he
    have ht : physicalWeight a (planeState J) = 0 := not_ne_iff.mp
      (fun hn => hz ((planeWeightIff a hj hb).mp hn))
    have hn : ∀ u, embeddedShape h u ≠ a := fun u hu => he ⟨u,hu⟩
    simp [hn,ht]

theorem nestedLabelLaw {r : ℕ} {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word d n))
    (h : b ≤ d) (k : r ≤ b) (hr : 0 < r) (U : Rotation d) (W : Rotation b) (a : Diagram d n) :
    let J := randomFrame h U * randomFrame k W
    (planeState J).PosSemidef ∧ (planeState J).trace = 1 ∧
    ((schurRefinement M).effect (Prod.fst ⁻¹' {a}) * tensorPowMatrix (planeState J) n).trace =
      ∑ u : Diagram r n, if embeddedShape (k.trans h) u = a then
        physicalWeight u ((r : ℝ)⁻¹ • (1 : CMatrix (Fin r))) else 0 := by
  have hi := nestedIso (randomFrameIso h U) (randomFrameIso k W)
  exact ⟨planePositive _,planeTrace hi hr,labelDistribution M (k.trans h) hr hi a⟩

end
end TrimmedKeyl487
