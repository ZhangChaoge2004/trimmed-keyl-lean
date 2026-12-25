import Papers.TrimmedKeyl487.Retained

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

def inFlag (σ : CMatrix (ModelIndex h)) := modelBasis h * σ * (modelBasis h)ᴴ

theorem inFlagPositive {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef) :
    (inFlag h σ).PosSemidef := hp.mul_mul_conjTranspose_same _

theorem inFlagTrace (σ : CMatrix (ModelIndex h)) :
    (inFlag h σ).trace = σ.trace := by
  rw [inFlag,trace_mul_cycle,show (modelBasis h)ᴴ * modelBasis h = 1 from basisIso _,Matrix.one_mul]

theorem inFlagPairing (σ : CMatrix (ModelIndex h)) (P : CMatrix (FlagIndices h)) :
    (inFlag h σ * P).trace = (σ * ((modelBasis h)ᴴ * P * modelBasis h)).trace := by
  rw [inFlag]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (modelBasis h)]
  simp only [Matrix.mul_assoc]

def trimDensity (σ : CMatrix (ModelIndex h)) (U : FlagUnitary d) : ℝ :=
  (σ * trimEffect h K U).trace.re

theorem trimDensityFlag (σ : CMatrix (ModelIndex h)) (U : FlagUnitary d) :
    trimDensity h K σ U = TKBounds.cartanBlockDensity h (cutOrder h K) (inFlag h σ) U := by
  rw [trimDensity,trimCompression,Matrix.mul_smul,trace_smul,smul_eq_mul,
    TKBounds.cartanBlockDensity,inFlagPairing]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rfl

theorem trimNonnegative {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef) (U : FlagUnitary d) :
    0 ≤ trimDensity h K σ U := by
  rw [trimDensityFlag]
  exact TKBounds.cartanDensityNonneg _ _ _ (inFlagPositive h hp) _

variable [NeZero d]
local instance trimMeas {m : ℕ} : MeasurableSpace (FlagUnitary m) := borel _
local instance trimBorel {m : ℕ} : BorelSpace (FlagUnitary m) := ⟨rfl⟩

theorem trimIntegral (σ : CMatrix (ModelIndex h)) (g : FlagUnitary d → ℝ) (hg : Continuous g) :
    (∫ U, g U * trimDensity h K σ U ∂TKBounds.flagHaar d) =
      (retainedState h K σ * keylMoment (shortCols h K) g).trace.re := by
  simp only [trimDensityFlag]
  rw [TKBounds.cartanBlockMoment h (cutOrder h K) _ g hg,retainedPairing,
    keylIntegral _ g hg,cutCompression,inFlagPairing]
  rfl

theorem trimMass (σ : CMatrix (ModelIndex h)) :
    (∫ U, trimDensity h K σ U ∂TKBounds.flagHaar d) = σ.trace.re := by
  have he := trimIntegral h K σ (fun _ => 1) continuous_const
  simpa only [one_mul,keylNormalized,Matrix.mul_one,retainedTrace] using he

theorem inFlagExp (σ : CMatrix (ModelIndex h)) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (t : ℝ) :
    (inFlag h σ * exp (t • TKBounds.sectorGenerator h A)).trace =
      (σ * exp (t • modelGen h A)).trace := by
  rw [inFlagPairing]
  have he : (modelBasis h)ᴴ * exp (t • TKBounds.sectorGenerator h A) * modelBasis h =
      exp (t • modelGen h A) := by
    apply expCompression _ _ (modelBasis h) (basisIso _)
    rw [Matrix.smul_mul,Matrix.mul_smul,genOnBasis h ha]
  rw [he]

theorem trimMGF {σ : CMatrix (ModelIndex h)} (hp : σ.PosSemidef) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    let s := shortCols h K
    let N := ((∑ i, (h i).val : ℕ) : ℝ)
    let c := (rowCount s : ℝ) * (A*A).trace.re
    (∫ U, Real.exp (t * TKBounds.sectorRead s A U) * trimDensity h K σ U ∂TKBounds.flagHaar d) ≤
      Real.exp (t * (discarded h K : ℝ) + (-t - Real.log (1-t)) * (N+c)) *
        (σ * exp (t • modelGen h A)).trace.re := by
  have he := TKBounds.mixedSingleShapeFlagMGF h (cutOrder h K) _ (inFlagPositive h hp)
    A ha hn t ht ht1
  simp only [inFlagExp h σ ha] at he
  simp only [trimDensityFlag,discarded,Nat.cast_sum]
  exact he

end
end TrimmedKeyl487
